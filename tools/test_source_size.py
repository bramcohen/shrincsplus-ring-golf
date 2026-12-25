"""Exercise the source inventory using a small repository and the real build CLI."""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile
import unittest


class SourceSizeTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.script = self.root / 'tools' / 'build.py'
        self.script.parent.mkdir()
        shutil.copyfile(Path(__file__).with_name('build.py'), self.script)
        (self.root / 'tables').mkdir()
        (self.root / 'tables/EXCLUDED.csv').write_text('module\nOmitted\n')

    def module(self, name, text, size=None):
        path = self.root / 'src' / (name.replace('.', '/') + '.lean')
        path.parent.mkdir(parents=True, exist_ok=True)
        data = text.encode('utf-8')
        with path.open('wb') as out:
            out.write(data)
            if size is not None:
                out.truncate(size)
        return len(data)

    def report(self, *targets, status=0):
        # No installed packages or working Lean executable are needed for the inventory.
        result = subprocess.run(
            [sys.executable, '-B', self.script, '--source-size', *targets],
            env={**os.environ, 'LEAN_PATH': str(self.root), 'PATH': ''},
            capture_output=True, text=True)
        self.assertEqual(result.returncode, status, result.stdout + result.stderr)
        self.assertFalse((self.root / '.build').exists())
        return result.stdout

    def test_shared_imports_and_directories_count_once(self):
        total = self.module('A', 'import B.C.Left\nimport B.C.Right\n')
        total += self.module('B.C.Left', 'import Common\n')
        total += self.module('B.C.Right', 'import Common\nimport Mathlib\n')
        total += self.module('Common', '/- import Omitted -/\ndef x := "λ"\n')
        self.module('Unused', 'import Omitted\n')
        report = self.report('A', 'B.C.Left')
        self.assertIn('6/1000 entries (4 files, 2 directories)', report)
        self.assertIn(f'{total}/33554432 bytes', report)

    def test_header_comments_do_not_turn_a_missing_import_into_a_size_pass(self):
        self.module('A', 'import /- see note -/ B\nimport Omitted\n')
        self.module('B', 'import Std\n')
        report = self.report('A', status=2)
        self.assertIn('2 files', report)
        self.assertIn('Omitted', report)

    def test_incomplete_until_restored(self):
        self.module('Uniform2754Roots', 'import Omitted\nimport Typo\n')
        report = self.report(status=2)
        self.assertIn('incomplete', report)
        self.assertIn('Omitted', report)
        self.assertIn('Typo', report)
        self.assertIn('Omitted', self.report('Omitted', status=2))
        self.module('Omitted', 'import Lean\n')
        self.assertIn('Typo', self.report(status=2))
        self.module('Typo', 'import Std\n')
        self.assertIn('3/1000 entries', self.report())

    def test_cycle_reports_import_order_instead_of_a_size_verdict(self):
        self.module('A', 'import B\n')
        self.module('B', 'import C\n')
        self.module('C', 'import A\n')
        result = subprocess.run([sys.executable, '-B', self.script, '--source-size', 'A'],
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertEqual(result.stdout, '')
        self.assertEqual(result.stderr.strip(), 'local import cycle: A -> B -> C -> A')

    def test_selected_exclusion_is_not_its_own_importer(self):
        self.module('Root', 'import Omitted\n')
        cmd = [sys.executable, '-B', self.script, '--missing-tables', 'Omitted']
        report = subprocess.check_output(cmd, text=True)
        self.assertIn('Omitted imported by 0 module(s)', report)
        self.assertIn('0 excluded-table references to 1 tables', report)
        report = subprocess.check_output([*cmd, 'Root'], text=True)
        self.assertIn('Omitted imported by 1 module(s): Root', report)
        self.assertIn('1 excluded-table references to 1 tables', report)

    def test_missing_target_and_conflicting_modes_do_not_pass(self):
        self.assertIn('Unknown', self.report('Unknown', status=2))
        self.module('A', 'import Lean\n')
        self.assertIn('--source-size', self.report('A', '--lake-globs', status=2))

    def test_per_file_and_total_limits_are_inclusive(self):
        limit = 8 * 1024**2
        for name in 'ABCD':
            self.module(name, 'def x := 0', size=limit)
        self.assertIn('33554432/33554432 bytes', self.report(*'ABCD'))
        self.module('E', 'a')
        self.assertIn('33554433/33554432 bytes', self.report(*'ABCDE', status=1))
        self.module('A', 'def x := 0', size=limit + 1)
        self.assertIn('A.lean', self.report('A', status=1))

    def test_directories_count_toward_limit(self):
        for i in range(999):
            self.module(f'Group.M{i}', 'def x := 0')
        self.module('A', ''.join(f'import Group.M{i}\n' for i in range(998)))
        self.assertIn('1000/1000 entries', self.report('A'))
        self.assertIn('1001/1000 entries', self.report('A', 'Group.M998', status=1))
