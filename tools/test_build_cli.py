"""Check build.py argument handling without a Lean installation."""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile
import unittest


class BuildCliTest(unittest.TestCase):
    def command(self, *args):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / 'tools').mkdir()
        shutil.copyfile(Path(__file__).with_name('build.py'), root / 'tools/build.py')
        (root / 'src').mkdir()
        for name in ('Uniform2754Roots', 'Other'):
            (root / 'src' / (name + '.lean')).write_text('')
        result = subprocess.run(
            [sys.executable, '-B', 'tools/build.py', *args], cwd=root,
            env={**os.environ, 'PATH': ''}, capture_output=True, text=True)
        self.assertFalse((root / '.build').exists(), 'unexpected build')
        return result

    def test_help_does_not_build(self):
        for flag in ('--help', '-h'):
            with self.subTest(flag=flag):
                result = self.command(flag)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn('--plan', result.stdout)
                self.assertIn('--source-size', result.stdout)

    def test_unknown_options_do_not_build_or_print_a_plan(self):
        for args in [('--paln',), ('Other', '--pla'), ('--plan', '--typo')]:
            with self.subTest(args=args):
                result = self.command(*args)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn(args[-1], result.stderr)
                self.assertEqual(result.stdout, '')

    def test_plan_between_targets_keeps_both(self):
        result = self.command('Uniform2754Roots', '--plan', 'Other')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('2 modules, 0 external imports', result.stdout)
