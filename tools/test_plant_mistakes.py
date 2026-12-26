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
