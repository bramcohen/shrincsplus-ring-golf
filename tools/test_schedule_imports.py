"""Check explicit scheduler targets with missing local dependencies."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


class ScheduleImportsTest(unittest.TestCase):
    def test_unknown_import_blocks_schedule_until_restored(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'tools').mkdir()
            for name in ('build.py', 'schedule.py'):
                shutil.copyfile(Path(__file__).with_name(name), root / 'tools' / name)
            (root / 'tables').mkdir()
            (root / 'tables/EXCLUDED.csv').write_text('module\nOmitted\n')
            src = root / 'src'
            src.mkdir()
            (src / 'Root.lean').write_text('import Leaf\n')
            (src / 'Leaf.lean').write_text('import Missing\nimport Omitted\n')
            (src / 'Other.lean').write_text('import Unrelated\n')
            table = root / 'times.csv'
            table.write_text('module,wall_s,cpu_s,peak_mib\nRoot,4,3,10\n')
            output = root / 'schedule.csv'
            cmd = [sys.executable, '-B', root / 'tools/schedule.py', '--table', table,
                   '--json', '--schedule-out', output, 'Root']

            result = subprocess.run(cmd, capture_output=True, text=True)
            self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
            self.assertIn('Missing', result.stderr)
            self.assertNotIn('Unrelated', result.stderr)
            self.assertEqual(result.stdout, '')
            self.assertFalse(output.exists())

            (src / 'Missing.lean').write_text('import Std\n')
            report = json.loads(subprocess.check_output(cmd))
            self.assertEqual(report['modules'], 3)
            self.assertEqual(report['excluded_tables_left_out'], ['Omitted'])
            self.assertTrue(output.exists())
