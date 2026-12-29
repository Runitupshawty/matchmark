"""Tests what action.yml runs, with a stand-in for Matchmark. GitHub runs the real one on two examples."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

import github_check

ROOT = Path(__file__).resolve().parent.parent

# Answers as the first word in the claim file says. `crash` is a program that ends like `different`, but says nothing.
PROGRAM = '''#!/bin/sh
echo "$*" >> "$(dirname "$0")/calls"
word=$(cat "$2" 2> /dev/null) || word=error
case $word in
  equivalent) code=0 ;; different) code=1 ;; unknown) code=2 ;; error) code=3 ;;
  crash) exit 1 ;;
  lies) echo "## Matchmark: equivalent"; exit 1 ;;
esac
printf '## Matchmark: %s\\n\\nThe reason for %s.\\n' "$word" "$word"
exit $code
'''


class ExpectationsTest(unittest.TestCase):
    def test_answers_after_a_colon(self):
        self.assertEqual(
            github_check.expectations('\n a.json \nb c.json: different\r\nd:e.json: equivalent or unknown\n\n'),
            [('a.json', ['equivalent']), ('b c.json', ['different']), ('d:e.json', ['equivalent', 'unknown'])])

    def test_mistakes(self):
        for text, reason in [('', 'no claim file'), (' \n', 'no claim file'), ('a.json: equal', "asks for 'equal'"),
                             ('a.json:', "asks for ''"), ('a.json: error', "asks for 'error'"),
                             (': different', 'names no file'), ('a.json\na.json: unknown', 'there twice')]:
            with self.subTest(text), self.assertRaisesRegex(SystemExit, reason):
                github_check.expectations(text)

    def test_seconds(self):
        self.assertEqual(github_check.seconds('90'), '90')
        for text in ['', '0', '-1', '1.5', '5 --fresh']:
            with self.subTest(text), self.assertRaises(SystemExit):
                github_check.seconds(text)

    def test_the_release_is_the_one_of_the_action(self):
        self.assertIn(f'version = "{github_check.version("")}"', (ROOT / 'lakefile.toml').read_text(encoding='utf-8'))
        self.assertEqual(github_check.version('v0.2.0'), '0.2.0')
        for text in ['latest', '../0.2.0', '0.2.0\nkey=x']:
            with self.subTest(text), self.assertRaises(SystemExit):
                github_check.version(text)


class SummaryTest(unittest.TestCase):
    def test_what_needs_a_look_comes_first(self):
        text = github_check.summary([('good.json', ['equivalent'], 'equivalent', 'all fine'),
                                     ('bad.json', ['equivalent'], 'different', 'look here')])
        self.assertIn('1 of 2 answers are not the expected ones.', text)
        self.assertIn('| ❌ | <code>bad.json</code> | different | equivalent |', text)
        self.assertLess(text.index('look here'), text.index('all fine'))

    def test_a_path_cannot_write_markdown(self):
        text = github_check.summary([('a|b</code>[x](y).json', ['equivalent'], 'equivalent', '')])
        self.assertIn('<code>a&#124;b&#60;/code&#62;&#91;x&#93;(y).json</code>', text)

    def test_every_answer_is_there_even_if_the_details_are_too_long(self):
        results = [(f'{n}.json', ['equivalent'], 'equivalent', 'ä' * 400) for n in range(20)]
        text = github_check.summary(results, limit=4000)
        self.assertLessEqual(len(text.encode()), 4000)
        for n in range(20):
            self.assertIn(f'<code>{n}.json</code> | equivalent |', text)
        self.assertIn('no room', text)


class RunTest(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.folder = Path(temporary.name).resolve() / 'a folder'
        self.project = self.folder / 'project'
        self.project.mkdir(parents=True)
        for word in ['equivalent', 'different', 'unknown', 'error', 'crash', 'lies']:
            (self.project / f'{word}.json').write_text(word, encoding='utf-8')
        self.program = self.folder / 'matchmark'
        self.program.write_text(PROGRAM, encoding='utf-8')
        self.program.chmod(0o755)

    def run_action(self, claims, *arguments, **settings):
        """The exit code and output, the summary and the outputs of one step."""
        files = {name: self.folder / name for name in ['GITHUB_STEP_SUMMARY', 'GITHUB_OUTPUT']}
        for file in files.values():
            file.write_text('', encoding='utf-8')
        result = subprocess.run(
            [sys.executable, '-I', str(ROOT / 'tools/github_check.py'), *arguments], cwd=self.folder,
            env={**os.environ, 'GITHUB_WORKSPACE': str(self.project), 'CLAIMS': claims, 'SECONDS_EACH': '60',
                 'VERSION': '', **{name: str(file) for name, file in files.items()}, **settings},
            capture_output=True, encoding='utf-8')
        return result, *(file.read_text(encoding='utf-8') for file in files.values())

    def compare(self, claims):
        return self.run_action(claims, 'compare', str(self.program))

    def test_expected_answers(self):
        result, summary, outputs = self.compare(
            'equivalent.json\ndifferent.json: different\nunknown.json: equivalent or unknown')
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for word in ['equivalent', 'different', 'unknown']:
            self.assertIn(f'The reason for {word}.', summary)
        self.assertEqual(outputs, 'finished=true\n')
        calls = (self.folder / 'calls').read_text(encoding='utf-8').splitlines()
        self.assertEqual(calls[0], f'compare {self.project}/equivalent.json --seconds 60 --markdown')

    def test_any_other_answer_fails_and_the_rest_is_still_compared(self):
        for claims in ['different.json', 'unknown.json', 'unknown.json: different', 'error.json',
                       'equivalent.json: different', 'missing.json', 'error.json: equivalent or different or unknown',
                       'crash.json: different', 'lies.json', 'lies.json: different']:
            with self.subTest(claims):
                result, summary, outputs = self.compare(claims + '\nequivalent.json: equivalent or unknown'
                                                        if 'equivalent.json' not in claims else claims)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn('::error::', result.stdout)
                self.assertIn('❌', summary)
                self.assertEqual(outputs, 'finished=true\n')
                if 'equivalent.json' not in claims:
                    self.assertIn('| ✅ | <code>equivalent.json</code> |', summary)

    def test_a_mistake_in_the_list_compares_nothing(self):
        result, summary, outputs = self.compare('equivalent.json\ndifferent.json: diferent')
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('diferent', result.stderr)
        self.assertEqual((summary, outputs), ('', ''))
        self.assertFalse((self.folder / 'calls').exists())

    def key(self, claims, **settings):
        result, _, outputs = self.run_action(claims, 'settings', **settings)
        self.assertEqual(result.returncode, 0, result.stderr)
        return re.search('^key=([0-9a-f]{64})$', outputs, re.M).group(1)

    def test_the_kept_proofs_are_saved_again_only_after_a_change(self):
        claims = 'equivalent.json\nunknown.json'
        before = self.key(claims)
        self.assertEqual(self.key(claims + ': unknown'), before)
        self.assertNotEqual(self.key(claims, SECONDS_EACH='90'), before)
        self.assertNotEqual(self.key(claims, VERSION='9.9.9'), before)
        self.assertNotEqual(self.key('equivalent.json'), before)
        (self.project / 'unknown.json').write_text('equivalent', encoding='utf-8')
        self.assertNotEqual(self.key(claims), before)


class ActionTest(unittest.TestCase):
    """What action.yml and its page have to agree on."""
    ACTION = (ROOT / 'action.yml').read_text(encoding='utf-8')
    PAGE = (ROOT / 'docs/github-check.md').read_text(encoding='utf-8')

    def test_the_page_names_every_input(self):
        inputs = re.findall('^  ([a-z]+):$', self.ACTION.split('\ninputs:')[1].split('\nruns:')[0], re.M)
        self.assertEqual(inputs, ['claims', 'seconds', 'version'])
        for name in inputs:
            self.assertIn(f'| `{name}` |', self.PAGE)

    def test_no_step_starts_in_the_folder_of_the_project(self):
        steps = self.ACTION.split('\n    - name: ')[1:]
        self.assertEqual(len(steps), 5)
        for step in steps:
            if '\n      run:' in step:
                self.assertIn('\n      working-directory: ${{ runner.temp }}\n', step)
                # an input inside a script would be run as a part of it
                self.assertNotIn('${{', step.split('\n      run:')[1])
            else:
                self.assertRegex(step, r'uses: actions/cache/(restore|save)@[0-9a-f]{40} #')


if __name__ == '__main__':
    unittest.main()
