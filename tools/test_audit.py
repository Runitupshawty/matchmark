"""Makes sure that the audit finds what it looks for, with a small library full of bad examples."""
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent

LAKEFILE = '''name = "sample"

[[lean_lib]]
name = "Sample"
globs = ["Sample.*"]
'''

FILES = {
    'Sample.lean': 'theorem fine (a b : Prop) : a ∧ b → b ∧ a := fun h => ⟨h.2, h.1⟩\n',
    'Sample/Sorry.lean': 'theorem open_question : 1 = 2 := sorry\n',
    'Sample/Axiom.lean': 'axiom wish : 1 = 2\ntheorem granted : 2 = 1 := wish.symm\n',
    'Sample/Native.lean': 'theorem compiled : 2 ^ 10 = 1024 := by native_decide\n',
    'Sample/Tricks.lean': 'unsafe def allowedHere : Nat := 1\n',
    'Sample/Trusted/Good.lean': '''import Std.Data.HashMap
import Sample.Trusted.Base
inductive Color | red | green
  deriving DecidableEq, Repr
def count : List Nat → Nat
  | [] => base
  | _ :: rest => count rest + 1
theorem classical (p : Prop) : p ∨ ¬ p := Classical.em p
''',
    'Sample/Trusted/Base.lean': 'def base : Nat := 0\n',
    'Sample/Trusted/Import.lean': 'import Sample.Tricks\n',
    'Sample/Trusted/Unsafe.lean': 'unsafe def loose : Nat := 1\n',
    'Sample/Trusted/Partial.lean': 'partial def forever (n : Nat) : Nat := forever (n + 1)\n',
    'Sample/Trusted/Other.lean': '''def fast (_ : Nat) : Nat := 1
@[implemented_by fast] def slow (n : Nat) : Nat := n
''',
    'Sample/Trusted/Extern.lean': '@[extern "somewhere_else"] def outside (n : Nat) : Nat := n\n',
    'Sample/Trusted/Csimp.lean': '''def plain (n : Nat) : Nat := n
def clever (n : Nat) : Nat := n
@[csimp] theorem plain_eq_clever : plain = clever := rfl
''',
}

EXPECTED = [
    'Sample.Axiom: granted uses the axiom wish',
    'Sample.Axiom: wish uses the axiom wish',
    'Sample.Native: compiled uses the axiom compiled._native',
    'Sample.Native: compiled._native.native_decide.ax_1_1 uses the axiom compiled._native',
    'Sample.Sorry: open_question uses the axiom sorryAx',
    'Sample.Trusted.Csimp: plain_eq_clever is csimp',
    'Sample.Trusted.Extern: outside is extern',
    'Sample.Trusted.Import: imports Sample.Tricks',
    'Sample.Trusted.Other: slow is implemented_by',
    'Sample.Trusted.Partial: forever is partial or opaque',
    'Sample.Trusted.Unsafe: loose is unsafe',
]


class AuditTest(unittest.TestCase):
    def test_bad_examples(self):
        with tempfile.TemporaryDirectory() as folder:
            files = {**FILES, 'lakefile.toml': LAKEFILE,
                     'lean-toolchain': (ROOT / 'lean-toolchain').read_text(encoding='utf-8')}
            for name, text in files.items():
                path = Path(folder) / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding='utf-8')

            def run(*command):
                return subprocess.run(command, cwd=folder, capture_output=True, encoding='utf-8')

            built = run('lake', 'build', 'Sample')
            self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
            audit = run('lake', 'env', 'lean', '--run', str(ROOT / 'tools/audit.lean'), 'Sample')
            self.assertEqual(audit.returncode, 1, audit.stderr)
            found = sorted(audit.stderr.splitlines())
            self.assertEqual(len(found), len(EXPECTED), audit.stderr)
            for line, start in zip(found, EXPECTED):
                self.assertTrue(line.startswith(start), f'{line!r} should start with {start!r}')


if __name__ == '__main__':
    unittest.main()
