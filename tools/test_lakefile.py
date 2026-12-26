from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parent.parent


def imports(module):
    """The files of this repository that a module imports, also through others."""
    found, waiting = set(), [module]
    while waiting:
        for name in re.findall(r'^import (\S+)$', waiting.pop().read_text(encoding='utf-8'), re.M):
            file = ROOT / (name.replace('.', '/') + '.lean')
            if file.exists() and file not in found:
                found.add(file)
                waiting.append(file)
    return found


class LakefileTest(unittest.TestCase):
    def test_included_files_are_declared(self):
        """Lake sees a change in a file that `include_str` reads only if it knows about the file."""
        text = (ROOT / 'lakefile.toml').read_text(encoding='utf-8')
        needs = re.findall(r'"(.+?)"', re.search(r'^needs = \[(.*?)\]', text, re.M | re.S).group(1))
        declared = {ROOT / path for name, path in re.findall(
            r'^\[\[input_file\]\]\nname = "(.+)"\npath = "(.+)"$', text, re.M) if name in needs}
        self.assertEqual(len(declared), len(needs))
        checked = 0
        for module in sorted((ROOT / 'Matchmark').rglob('*.lean')):
            code = re.sub(r'/-.*?-/', '', module.read_text(encoding='utf-8'), flags=re.S)
            for name in re.findall(r'include_str "(.+?)"', code):
                file = (module.parent / name).resolve()
                self.assertIn(file, declared | imports(module), f'{module.name} includes {name}: add it '
                              'to lakefile.toml, as an input_file and to needs')
                checked += 1
        self.assertGreater(checked, 0)


if __name__ == '__main__':
    unittest.main()
