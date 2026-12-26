import datetime
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).with_name('readings.py').resolve()


class ReadingTests(unittest.TestCase):
    """In a repository on the branch `task/work`, which starts where `origin/main` is."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.git('init', '--quiet')
        self.git('config', 'user.name', 'Test')
        self.git('config', 'user.email', 'test@example.invalid')
        self.commit({'Matchmark/Trusted/A.lean': 'one\n\ntwo\n\nthree\n', 'Matchmark/Cli.lean': 'one\n',
                     'docs/readings/README.md': '# Readings\n'})
        self.git('update-ref', 'refs/remotes/origin/main', 'HEAD')
        self.git('switch', '--quiet', '-c', 'task/work')

    def git(self, *args):
        return subprocess.run(['git', *args], cwd=self.root, check=True, capture_output=True,
                              encoding='utf-8').stdout.strip()

    def write(self, files):
        for name, text in files.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding='utf-8', newline='\n')

    def commit(self, files):
        self.write(files)
        self.git('add', '.')
        self.git('commit', '--quiet', '-m', 'A change')

    def commit_on_main(self, files):
        self.git('switch', '--quiet', '--detach', 'origin/main')
        self.commit(files)
        self.git('update-ref', 'refs/remotes/origin/main', 'HEAD')
        self.git('switch', '--quiet', 'task/work')

    def run_tool(self, *args, folder='.'):
        return subprocess.run([sys.executable, str(SCRIPT), *args], cwd=self.root / folder,
                              capture_output=True, encoding='utf-8')

    def add(self, *files):
        result = self.run_tool('add', 'Somebody', 'All of it.', *files)
        self.assertEqual(result.returncode, 0, result.stderr)

    def assertWaiting(self, *names, commit=(), folder='.'):
        result = self.run_tool(*commit, folder=folder)
        self.assertEqual(re.findall('^  (.+)$', result.stderr, re.M), list(names), result.stderr)
        self.assertEqual(result.returncode, 1 if names else 0)

    def test_every_change_waits_for_a_reader(self):
        self.assertWaiting()
        for name in ['Main.lean', 'Matchmark/Certificate.lean', 'Matchmark/Cli.lean', 'Matchmark/Show.lean',
                     'Matchmark/Trusted/A.lean', 'Matchmark/Trusted/deep/new.txt', 'lean-toolchain',
                     'tools/audit.lean', 'tools/readings.py']:
            for text in ['changed\n', 'changed again\n']:
                self.write({name: text})
                self.assertWaiting(name)
                self.add()
                self.assertWaiting()

    def test_deletion_needs_a_reading_of_the_removed_version(self):
        (self.root / 'Matchmark/Trusted/A.lean').unlink()
        self.assertWaiting('Matchmark/Trusted/A.lean')
        self.add()
        self.assertWaiting()
        self.git('add', '-A')
        self.git('commit', '--quiet', '-m', 'Remove a file')
        self.assertWaiting(commit=['HEAD'])

    def test_renamed_file_with_spaces_and_unicode_needs_both_readings(self):
        old = self.root / 'Matchmark/Trusted/A.lean'
        new = self.root / 'Matchmark/Trusted/new café.lean'
        old.rename(new)
        self.assertWaiting('Matchmark/Trusted/A.lean', 'Matchmark/Trusted/new café.lean')
        self.add('Matchmark/Trusted/new café.lean')
        self.assertWaiting('Matchmark/Trusted/A.lean')
        self.add()
        self.git('add', '-A')
        self.git('commit', '--quiet', '-m', 'Rename')
        self.assertWaiting(commit=['HEAD'])

    def test_symlink_cannot_pass_as_a_regular_file(self):
        path = self.root / 'Matchmark/Cli.lean'
        path.unlink()
        path.symlink_to('one\n')
        self.assertIn('Matchmark/Cli.lean is a link', self.run_tool().stderr)
        self.git('add', '-A')
        self.git('commit', '--quiet', '-m', 'Replace with a link')
        self.assertIn('Matchmark/Cli.lean is a link', self.run_tool('HEAD').stderr)

    def test_other_files_wait_for_nobody(self):
        self.write({'Matchmark/Prove/A.lean': 'new\n', 'Matchmark/Trusted.lean': 'new\n', 'docs/A.md': 'new\n'})
        self.assertWaiting()

    def test_going_back_needs_no_reader(self):
        self.write({'Matchmark/Cli.lean': 'two\n'})
        self.assertWaiting('Matchmark/Cli.lean')
        self.write({'Matchmark/Cli.lean': 'one\n'})
        self.assertWaiting()

    def test_a_commit_brings_its_own_reading(self):
        self.commit({'Matchmark/Cli.lean': 'two\n'})
        self.add()
        self.assertWaiting()
        self.assertWaiting('Matchmark/Cli.lean', commit=['HEAD'])
        self.commit({})
        self.assertWaiting(commit=['HEAD'])
        self.write({'Matchmark/Cli.lean': 'three\n'})
        self.assertWaiting(commit=['HEAD'])

    def test_what_others_changed_on_main(self):
        self.write({'Matchmark/Trusted/A.lean': 'ONE\n\ntwo\n\nthree\n'})
        self.add()
        self.commit({})
        self.commit_on_main({'Matchmark/Cli.lean': 'two\n'})
        self.assertWaiting()
        self.git('merge', '--quiet', '--no-edit', 'origin/main')
        self.assertWaiting()
        # both changed this file: nobody has read the two changes together
        self.commit_on_main({'Matchmark/Trusted/A.lean': 'one\n\ntwo\n\nTHREE\n'})
        self.assertWaiting()
        self.git('merge', '--quiet', '--no-edit', 'origin/main')
        self.assertWaiting('Matchmark/Trusted/A.lean')

    def test_what_is_written_down(self):
        self.write({'Matchmark/Cli.lean': 'two\n'})
        result = self.run_tool('add', ' Somebody ', 'word ' * 30 + '\n\n The end. ')
        today = datetime.date.today().isoformat()
        self.assertEqual(result.stdout, f'Wrote docs/readings/{today}-work.md. Commit and push it.\n')
        version = self.git('hash-object', 'Matchmark/Cli.lean')[:12]
        self.assertEqual((self.root / f'docs/readings/{today}-work.md').read_text(encoding='utf-8'),
                         f'# work\n\nRead on {today} by Somebody:\n\n- `{version}` `Matchmark/Cli.lean`\n\n'
                         + ' '.join(['word'] * 20) + '\n' + ' '.join(['word'] * 10) + '\n\nThe end.\n')
        self.add('Matchmark/Trusted/A.lean', 'Matchmark/Cli.lean')
        text = (self.root / f'docs/readings/{today}-work-2.md').read_text(encoding='utf-8')
        self.assertEqual(re.findall('^- `.{12}` `(.+)`$', text, re.M), ['Matchmark/Trusted/A.lean', 'Matchmark/Cli.lean'])

    def test_what_cannot_be_written_down(self):
        self.assertEqual(self.run_tool('add', 'Somebody', 'There is no change.').returncode, 1)
        self.write({'Matchmark/Cli.lean': 'two\n', 'docs/A.md': 'new\n'})
        for args in [['Somebody'], ['Somebody', ' '], ['', 'All of it.'], ['Somebody', 'All of it.', 'docs/A.md']]:
            self.assertEqual(self.run_tool('add', *args).returncode, 1)
        self.assertWaiting('Matchmark/Cli.lean')

    def test_in_another_folder(self):
        self.write({'Matchmark/Cli.lean': 'two\n'})
        self.assertWaiting('Matchmark/Cli.lean', folder='docs')


if __name__ == '__main__':
    unittest.main()
