"""Exercise the scheduler's missing-row policies on a selected closure."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


class ScheduleTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / 'src').mkdir()
        (root / 'src/Leaf.lean').write_text('import Lean\n')
        (root / 'src/Root.lean').write_text('import Leaf\n')
        (root / 'tools').mkdir()
        for name in ('build.py', 'schedule.py'):
            shutil.copyfile(Path(__file__).with_name(name), root / 'tools' / name)
        table = root / 'times.csv'
        table.write_text('module,wall_s,cpu_s,peak_mib\nRoot,4,3,10\n')
        self.cmd = [sys.executable, '-B', root / 'tools/schedule.py', '--table', table, '--json']

    def test_no_measurements_in_selected_closure(self):
        for policy in ('p90', 'median'):
            with self.subTest(policy=policy):
                result = subprocess.run([*self.cmd, '--missing', policy, 'Leaf'],
                                        text=True, capture_output=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn('--missing zero', result.stderr)
                self.assertEqual(result.stdout, '')

    def test_explicit_zero_needs_no_measurements(self):
        report = json.loads(subprocess.check_output([*self.cmd, '--missing', 'zero', 'Leaf']))
        self.assertEqual(report['makespan_s'], 0)
        self.assertEqual(report['missing_modules'], ['Leaf'])

    def test_one_measurement_supplies_the_default(self):
        report = json.loads(subprocess.check_output([*self.cmd, 'Root']))
        self.assertEqual(report['makespan_s'], 8)
        self.assertEqual(report['peak_sum_mib'], 10)
