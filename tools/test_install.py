"""Tests tools/install.sh and tools/release.py with releases made of stand-in programs.

The program, elan and Lean are small scripts here, so these tests need no network and no build. The
release workflow installs the real program on each system it builds for.
"""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

import release

ROOT = Path(__file__).resolve().parent.parent
TOOLCHAIN = (ROOT / 'lean-toolchain').read_text(encoding='utf-8').strip()
PLATFORM = 'linux-x86_64'
ARCHIVE = f'matchmark-{PLATFORM}.tar.gz'


def script(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text('#!/bin/sh\n' + text, encoding='utf-8')
    path.chmod(0o755)
    return path


def program(path, version):
    return script(path, f'if [ "$1" = --version ]; then echo "matchmark {version} with {TOOLCHAIN}"; exit; fi\n'
                  'echo "first on PATH: ${PATH%%:*}"\nfor a in "$@"; do echo "argument: $a"; done\nexit 2\n')


def publish(folder, version):
    """What a release holds: the archive and the checksums."""
    release.pack(program(folder / 'build/matchmark', version), PLATFORM, folder / 'release')
    archive = folder / 'release' / ARCHIVE
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    (folder / 'release/SHA256SUMS').write_text(f'{digest}  {ARCHIVE}\n', encoding='utf-8')


class InstallTest(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        # a space, because folders have them
        self.folder = Path(temporary.name).resolve() / 'a folder'
        self.fake = self.folder / 'fake'
        self.prefix = self.folder / 'home/.local'
        self.log = self.folder / 'elan.log'
        script(self.fake / 'uname', 'if [ "$1" = -s ]; then echo Linux; else echo x86_64; fi\n')
        self.elan(self.fake / 'elan')
        publish(self.folder, '1.2.3')

    def elan(self, path):
        return script(path, f'echo "$*" >> "{self.log}"\n'
                      'echo "Lake version 5.0.0 (Lean version 4.37.1)"\n')

    def install(self, **settings):
        environment = {'HOME': str(self.folder / 'home'), 'PATH': f'{self.fake}:/usr/bin:/bin',
                       'MATCHMARK_DOWNLOAD': (self.folder / 'release').as_uri(), **settings}
        # from standard input, as the command in the README runs it
        with (ROOT / 'tools/install.sh').open('rb') as source:
            return subprocess.run(['bash'], stdin=source, env=environment, cwd=self.folder,
                                  capture_output=True, encoding='utf-8')

    def run_installed(self, *arguments, prefix=None):
        return subprocess.run([str((prefix or self.prefix) / 'bin/matchmark'), *arguments],
                              env={'HOME': str(self.folder / 'home'), 'PATH': '/usr/bin:/bin'},
                              capture_output=True, encoding='utf-8')

    def assert_stopped(self, result, reason):
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertIn(reason, result.stderr)
        self.assertFalse((self.prefix / 'bin/matchmark').exists())
        self.assertFalse((self.prefix / 'lib/matchmark/matchmark').exists())

    def test_installs_the_program_and_lean(self):
        result = self.install()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.log.read_text(encoding='utf-8'), f'run --install {TOOLCHAIN} lake --version\n')
        self.assertIn('matchmark 1.2.3', self.run_installed('--version').stdout)
        # Lean's programs are found even if elan is on nobody's PATH, and the exit code comes through
        answer = self.run_installed('compare', 'my claim.json')
        self.assertEqual(answer.returncode, 2, answer.stderr)
        self.assertEqual(answer.stdout, f'first on PATH: {self.fake}\nargument: compare\nargument: my claim.json\n')

    def test_the_folder_can_be_chosen(self):
        other = self.folder / "Ann's tools"
        result = self.install(MATCHMARK_PREFIX=str(other))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('matchmark 1.2.3', self.run_installed('--version', prefix=other).stdout)

    def test_wrong_checksum(self):
        with (self.folder / 'release' / ARCHIVE).open('ab') as archive:
            archive.write(b'x')
        self.assert_stopped(self.install(), 'checksum')
        self.assertFalse(self.log.exists())

    def test_wrong_checksum_keeps_what_is_installed(self):
        self.assertEqual(self.install().returncode, 0)
        publish(self.folder, '2.0.0')
        (self.folder / 'release/SHA256SUMS').write_text(f'{"0" * 64}  {ARCHIVE}\n', encoding='utf-8')
        self.assertNotEqual(self.install().returncode, 0)
        self.assertIn('matchmark 1.2.3', self.run_installed('--version').stdout)

    def test_no_checksum_for_the_archive(self):
        (self.folder / 'release/SHA256SUMS').write_text(f'{"0" * 64}  another.tar.gz\n', encoding='utf-8')
        self.assert_stopped(self.install(), 'no checksum')

    def test_no_release(self):
        (self.folder / 'release/SHA256SUMS').unlink()
        self.assert_stopped(self.install(), 'could not download')

    def test_a_system_without_a_release(self):
        script(self.fake / 'uname', 'if [ "$1" = -s ]; then echo Darwin; else echo x86_64; fi\n')
        self.assert_stopped(self.install(), 'no release for Darwin on x86_64')

    def test_another_version_than_the_one_asked_for(self):
        self.assert_stopped(self.install(MATCHMARK_VERSION='9.9.9'), '9.9.9')

    def test_lean_cannot_be_installed(self):
        script(self.fake / 'elan', 'exit 1\n')
        self.assert_stopped(self.install(), TOOLCHAIN)

    def test_installs_elan_if_it_is_missing(self):
        (self.fake / 'elan').unlink()
        stand_in = self.elan(self.folder / 'elan')
        installer = script(self.folder / 'elan-init.sh',
                           f'echo "installer $*" >> "{self.log}"\n'
                           f'mkdir -p "$HOME/.elan/bin" && cp "{stand_in}" "$HOME/.elan/bin/elan"\n')
        # the only download that does not come from the release folder
        script(self.fake / 'curl', 'for a in "$@"; do last=$a; done\n'
               'case $last in\n'
               '  https://elan.lean-lang.org/elan-init.sh)\n'
               f'    while [ "$1" != -o ]; do shift; done; cp "{installer}" "$2" ;;\n'
               '  *) exec /usr/bin/curl "$@" ;;\n'
               'esac\n')
        result = self.install()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.log.read_text(encoding='utf-8').splitlines(),
                         ['installer -y --default-toolchain none --no-modify-path',
                          f'run --install {TOOLCHAIN} lake --version'])
        self.assertIn(f'first on PATH: {self.folder}/home/.elan/bin\n', self.run_installed('x').stdout)


class ReleaseTest(unittest.TestCase):
    def test_tag_lakefile_and_program_have_to_agree(self):
        version = release.version()
        with tempfile.TemporaryDirectory() as folder:
            good = program(Path(folder) / 'good', version)
            stale = program(Path(folder) / 'stale', '0.0.1')
            release.check(f'v{version}')
            release.check(f'v{version}', good)
            for tag, binary in [(version, None), (f'v{version}.1', good), ('v0.0.1', stale),
                                (f'v{version}', stale)]:
                with self.assertRaises(SystemExit, msg=(tag, binary)):
                    release.check(tag, binary)

    def test_the_built_program_has_the_version_of_the_lakefile(self):
        """`matchmark --version` reads lakefile.toml the way `Matchmark.Certificate.version` does."""
        text = (ROOT / 'lakefile.toml').read_text(encoding='utf-8')
        self.assertEqual(text.split('\nversion = "')[1].split('"')[0], release.version())

    def test_workflow_and_installer_know_the_same_systems(self):
        workflow = (ROOT / '.github/workflows/release.yml').read_text(encoding='utf-8')
        installer = (ROOT / 'tools/install.sh').read_text(encoding='utf-8')
        built = re.findall(r'platform: (\S+?) *\}', workflow)
        self.assertCountEqual(built, re.findall(r'platform=([a-z]+-\w+)', installer))
        for platform in built:
            self.assertIn(f'matchmark-{platform}.tar.gz', workflow)

    def test_actions_are_pinned(self):
        for workflow in (ROOT / '.github/workflows').glob('*.yml'):
            for action in re.findall(r'uses: (\S+)', workflow.read_text(encoding='utf-8')):
                if not action.startswith('./'):
                    self.assertRegex(action, r'@[0-9a-f]{40}$', workflow.name)


if __name__ == '__main__':
    unittest.main()
