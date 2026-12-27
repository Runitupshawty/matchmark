from pathlib import Path
import tempfile
import unittest

import skills


class SkillsTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.file = self.root / 'Tests/.agents/skills/write-tests/SKILL.md'
        self.file.parent.mkdir(parents=True)
        self.file.write_text('---\nname: write-tests\ndescription: Write tests.\n---\n\nSteps.\n')
        (self.root / 'AGENTS.md').write_text('## Skills\n\n| Job | Skill |\n|---|---|\n'
            '| Tests | [write tests](Tests/.agents/skills/write-tests/SKILL.md) |\n')
        skills.check(self.root, write=True)

    def problems(self):
        return '\n'.join(skills.check(self.root))

    def test_good(self):
        self.assertEqual(self.problems(), '')

    def test_bad_frontmatter(self):
        good = self.file.read_text()
        for bad in ['name: Bad', 'name: wrong-name', 'name: ' + 'a' * 65,
                    'description: [one, two]', 'description: "unfinished', 'description: >',
                    'description: # comment', 'description: true', 'description: - item', 'description:   ',
                    'description: ' + 'x' * 1025]:
            field = bad.split(':')[0]
            lines = good.splitlines()
            lines[1 if field == 'name' else 2] = bad
            self.file.write_text('\n'.join(lines) + '\n')
            self.assertTrue(self.problems(), bad)

    def test_long_skill(self):
        self.file.write_text(self.file.read_text() + '\n' * 121)
        self.assertIn('120 lines', self.problems())

    def test_duplicate(self):
        duplicate = self.root / '.agents/skills/write-tests/SKILL.md'
        duplicate.parent.mkdir(parents=True)
        duplicate.write_text(self.file.read_text())
        self.assertIn('duplicate name', self.problems())

    def test_missing_or_changed_forwarder(self):
        target = self.root / 'Tests/.claude/skills/write-tests/SKILL.md'
        target.unlink()
        self.assertIn('missing or out of date', self.problems())
        target.write_text('changed')
        self.assertIn('missing or out of date', self.problems())
        skills.check(self.root, write=True)
        self.assertEqual(self.problems(), '')

    def test_orphan(self):
        self.file.unlink()
        self.assertIn('no matching skill', self.problems())

    def test_table(self):
        agents = self.root / 'AGENTS.md'
        row = '| Tests | [write tests](Tests/.agents/skills/write-tests/SKILL.md) |\n'
        agents.write_text('## Skills\n')
        self.assertIn('listed 0 times', self.problems())
        agents.write_text('## Skills\n| Job | Skill |\n|---|---|\n' + row * 2)
        self.assertIn('listed 2 times', self.problems())
        agents.write_text('## Skills\n| Job | Skill |\n|---|---|\n| [extra](missing/SKILL.md) |\n')
        self.assertIn('unexpected skill link', self.problems())
        agents.write_text('## Skills\n| Job | Skill |\n|---|---|\n| Extra | no link |\n')
        self.assertIn('each skills table row', self.problems())

    def test_row_outside_table(self):
        agents = self.root / 'AGENTS.md'
        agents.write_text(agents.read_text() + '\nText.\n| extra | [other](missing/SKILL.md) |\n')
        self.assertIn('a row stands outside the skills table', self.problems())

    def test_repository(self):
        self.assertEqual(skills.check(skills.ROOT), [])


if __name__ == '__main__':
    unittest.main()
