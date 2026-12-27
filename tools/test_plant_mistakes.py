"""Checks that mutations are valid, isolated and reported honestly."""
import contextlib
import io
import sys
import unittest
from unittest.mock import patch

import plant_mistakes as plant


class MutationTests(unittest.TestCase):
    def test_names_and_sites(self):
        source = (plant.ROOT / plant.MODEL).read_text()
        self.assertGreaterEqual(len(plant.MISTAKES), 40)
        self.assertEqual(len({m[0] for m in plant.MISTAKES}), len(plant.MISTAKES))
        for name, old, new in plant.MISTAKES:
            with self.subTest(name=name):
                self.assertEqual(source.count(old), 1)
                self.assertNotEqual(old, new)

    def test_all_names_and_arm_sites(self):
        groups = (plant.MISTAKES, plant.ARM_MISTAKES, plant.FILE_MISTAKES,
                  plant.MEMORY_CLAIM_MISTAKES, plant.ARM_MODEL_MISTAKES)
        names = [entry[0] for group in groups for entry in group]
        self.assertEqual(len(names), len(set(names)))
        source = (plant.ROOT / plant.ARM_MODEL).read_text()
        for name, old, new in plant.ARM_MODEL_MISTAKES:
            with self.subTest(name=name):
                self.assertTrue(name.startswith('arm'))
                self.assertEqual(source.count(old), 1)
                self.assertNotEqual(old, new)

    def test_error_wins_over_missed_mistake(self):
        args = ['plant_mistakes.py', '--only', 'arm adds execution',
                '--only', 'memory read becomes write']
        with patch.object(sys, 'argv', args), \
             patch.object(plant, 'run_arm_model', return_value=1), \
             patch.object(plant, 'run_file', return_value=2):
            self.assertEqual(plant.main(), 2)

    def test_real_arm_build_and_comparisons(self):
        with patch.object(sys, 'argv', ['plant_mistakes.py', '--only', 'arm adds execution']):
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                self.assertEqual(plant.main(), 0)
            self.assertIn('noticed by QEMU comparison', out.getvalue())

    def test_real_build_and_comparisons(self):
        # Exercise the whole path, including the direct test for a return target.
        with patch.object(sys, 'argv', ['plant_mistakes.py', '--only', 'return keeps low bit']):
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                self.assertEqual(plant.main(), 0)
            self.assertIn('noticed by direct model test', out.getvalue())
            self.assertIn('Nobody noticed: none', out.getvalue())


if __name__ == '__main__':
    unittest.main()
