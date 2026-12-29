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

    def test_instructions(self):
        kinds = {CALL: 'a call', RETURN: None, '0000006f': None,  # a return and a jump forward
                 '00078067': 'a jump through a register, not a return',  # jr a5
                 '00812423': 'a load or store through sp',  # sw s0, 8(sp)
                 '00052503': 'a load or store through another register',  # lw a0, 0(a0)
                 'fe000ee3': 'a branch or jump back', '30047073': 'a system instruction',
                 '0ff0000f': 'a fence', '00c5a52f': 'an atomic instruction'}
        for word, kind in kinds.items():
            self.assertEqual(count_builds.instruction(int(word, 16)), kind, word)

    def test_jump_out_of_the_function(self):
        # ret; j back to it; j 8 bytes forward, which is behind the end; j 4 bytes back from the start
        self.assertEqual(count_builds.has({'left': [RETURN, 'ffdff06f'], 'right': [RETURN]}), {'a branch or jump back'})
        self.assertEqual(count_builds.has({'left': ['0080006f'], 'right': [RETURN]}), {'a jump out of the function'})
        self.assertEqual(count_builds.has({'left': ['ffdff06f'], 'right': [RETURN]}), {'a jump out of the function'})

    def test_instruction_that_the_model_leaves_out(self):
        self.assertEqual(count_builds.outside_model('the model does not cover instruction 3, 30047073'),
                         'a system instruction')
        self.assertIsNone(count_builds.outside_model('the code runs on past its last instruction'))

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
                     '     1  a call\n     0  of these loads', 'different:\n  b\n',
                     'data differs: .data', 'entry address differs']:
            self.assertIn(part, output)


if __name__ == '__main__':
    unittest.main()
