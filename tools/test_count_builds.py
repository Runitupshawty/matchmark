import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import count_builds

TOOL = Path(__file__).with_name('count_builds.py')

CALL = '000000ef'  # jal ra, 0
RETURN = '00008067'  # ret, which is jalr without a place to return to


class CountTest(unittest.TestCase):
    def test_reasons_lose_what_differs_between_functions(self):
        self.assertEqual(
            count_builds.group('instruction 2 of the left code, 00812423, uses memory, and the claim names none'),
            count_builds.group('instruction 41 of the right code, 0001a503, uses memory, and the claim names none'))
        self.assertEqual(count_builds.group('In 100 trial runs'), 'In N trial runs')

    def test_call(self):
        self.assertTrue(count_builds.calls({'left': [RETURN], 'right': [CALL, RETURN]}))
        self.assertFalse(count_builds.calls({'left': [RETURN], 'right': ['0000006f']}))  # a jump

    def test_command(self):
        reason = 'instruction 1 of the left code, 00052503, uses memory, and the claim names none'
        report = {'exitCode': 1, 'data': {'differing': ['.data']}, 'outside': ['entry address differs'], 'functions': [
            {'name': 'a', 'category': 'changed', 'answer': 'unknown', 'details': [reason], 'claim': 'a.json'},
            {'name': 'b', 'category': 'changed', 'answer': 'different', 'details': ['With all registers 0:']},
            {'name': 'c', 'category': 'same words but not covered', 'reason': 'the code runs on'}]}
        with tempfile.TemporaryDirectory() as folder:
            Path(folder, 'a.json').write_text(json.dumps({'left': [CALL], 'right': [RETURN]}))
            Path(folder, 'answers.json').write_text(json.dumps(report))
            output = subprocess.run([sys.executable, str(TOOL), 'answers.json'], cwd=folder, check=True,
                                    capture_output=True, text=True).stdout
        grouped = 'an instruction, uses memory, and the claim names none'
        for part in ['functions: 3', 'answers: 2', f'unknown, by the reason: 1\n     1  {grouped}',
                     f'with a call in the code, by the reason: 1\n     1  {grouped}', 'different:\n  b\n',
                     'data differs: .data', 'entry address differs']:
            self.assertIn(part, output)


if __name__ == '__main__':
    unittest.main()
