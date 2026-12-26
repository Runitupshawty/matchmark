from pathlib import Path
import tempfile
import unittest

import links


class LinksTest(unittest.TestCase):
    def broken(self, text):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / 'docs').mkdir()
            (root / 'docs/other.md').write_text(
                '# Hello, `world`!\n\n## Again\n\n## Again\n\n```\n# not a heading\n```\n', encoding='utf-8')
            (root / 'README.md').write_text(text, encoding='utf-8')
            return links.broken(root, ['README.md'])

    def test_good_links(self):
        self.assertEqual(self.broken(
            '# Top\n[a](docs/other.md) [b](docs) [c](docs/other.md#hello-world) [d](#top)\n'
            '[e](docs/other.md#again-1) [f](https://example.org/nothing)\n```\n[g](nothing.md)\n```\n'), [])

    def test_broken_links(self):
        for link in ['nothing.md', 'docs/other.md#not-a-heading', 'docs/other.md#again-2', '#bottom']:
            self.assertEqual(len(self.broken(f'# Top\n[a]({link})\n')), 1, link)


if __name__ == '__main__':
    unittest.main()
