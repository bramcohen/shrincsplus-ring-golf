"""Exercise scheduler inputs and missing-row policies on a selected closure."""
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
        self.table = root / 'times.csv'
        self.table.write_text('module,wall_s,cpu_s,peak_mib\nRoot,4,3,10\n')
        base = [sys.executable, '-B', root / 'tools/schedule.py', '--table', self.table]
        self.cmd = [*base, '--json']
        self.list_cmd = [*base, '--list-missing-on-path']

    def assert_rejected(self, diagnostic, *args):
        schedule = self.table.with_name('schedule.csv')
        result = subprocess.run([*self.cmd, '--schedule-out', schedule, *args, 'Root'],
                                text=True, capture_output=True, timeout=5)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(diagnostic, result.stderr)
        self.assertNotIn('Traceback', result.stderr)
        self.assertEqual(result.stdout, '')
        self.assertFalse(schedule.exists())

    def test_schedule_output_cannot_replace_measurements(self):
        original = self.table.read_bytes()
        alias = self.table.with_name('alias.csv')
        alias.hardlink_to(self.table)
        for output in (self.table, alias):
            with self.subTest(output=output):
                result = subprocess.run([*self.cmd, '--schedule-out', output, 'Root'],
                                        text=True, capture_output=True, timeout=5)
                self.assertEqual(self.table.read_bytes(), original)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn('--schedule-out', result.stderr)

    def test_empty_sample_with_header_allows_explicit_zero(self):
        self.table.write_text('# empty sample\nmodule,wall_s,cpu_s,peak_mib\n')
        report = json.loads(subprocess.check_output([*self.cmd, '--missing', 'zero', 'Root']))
        self.assertEqual(report['measured'], 0)
        self.assertEqual(report['missing'], 2)

    def test_invalid_table_schema_even_without_data(self):
        for contents in ('module,wall_s,peak_mib\n',
                         'module,wall_s,cpu_s,peak_mib,wall_s\nRoot,400,3,10,4\n'):
            with self.subTest(contents=contents):
                self.table.write_text(contents)
                self.assert_rejected('columns', '--missing', 'zero')

    def test_malformed_csv_cannot_shift_or_hide_measurements(self):
        for header, row in [('module,wall_s,cpu_s,peak_mib', 'Root,1,234,2,29000'),
                            ('module,wall_s,cpu_s,peak_mib', 'Root,1,2,"3'),
                            ('module,wall_s,cpu_s,peak_mib,source', 'Root,1,2,3')]:
            with self.subTest(row=row):
                self.table.write_text(f'{header}\n{row}\n')
                self.assert_rejected('CSV')

    def test_declared_extra_columns_and_quoted_commas(self):
        self.table.write_text('# timings\nmodule,wall_s,cpu_s,peak_mib,source,extra\n'
                              'Root,1234,2,29000,"host, one",\n')
        report = json.loads(subprocess.check_output([*self.cmd, 'Root']))
        self.assertEqual(report['rows_by_source'], {'host, one': 1})
        self.assertFalse(report['fits_memory'])

    def test_missing_module_name(self):
        for row in ('1,2,3,  ', '1,2,3'):
            with self.subTest(row=row):
                self.table.write_text(f'wall_s,cpu_s,peak_mib,module\n{row}\n4,3,10,Root\n')
                self.assert_rejected('module')

    def test_invalid_measurements(self):
        for column, values in [('wall_s', 'nan,3,10'), ('cpu_s', '4,-1,10'),
                               ('peak_mib', '4,3,inf'), ('wall_s', ',3,10')]:
            with self.subTest(values=values):
                self.table.write_text(f'module,wall_s,cpu_s,peak_mib\nRoot,{values}\n')
                self.assert_rejected(column)

    def test_invalid_schedule_parameters(self):
        for option, value in [('--workers', '1' + '0' * 310), ('--time-scale', '-1'), ('--mem-scale', 'nan'),
                              ('--cap-gib', 'inf'), ('--budget-hours', '-1'),
                              ('--mem-add-mib', 'nan'), ('--cap-gib', '1e308'),
                              ('--budget-hours', '1e308')]:
            with self.subTest(option=option):
                self.assert_rejected(option, option, value)

    def test_invalid_adjusted_resources(self):
        self.assert_rejected('peak', '--mem-add-mib', '-11')
        self.assert_rejected('time', '--time-scale', '1e308')

    def test_dependency_path_includes_zero_time_source(self):
        report = json.loads(subprocess.check_output([*self.cmd, '--missing', 'zero', 'Root']))
        self.assertEqual(report['critical_path_head'], ['Leaf', 'Root'])
        self.assertEqual(report['critical_path_without_row'], 1)

    def test_list_missing_on_selected_path(self):
        src = self.table.parent / 'src'
        (src / 'Root.lean').write_text('import Left\nimport Right\n')
        (src / 'Left.lean').write_text('import First\n')
        (src / 'First.lean').write_text('import Leaf\n')
        (src / 'Right.lean').write_text('import Other\n')
        (src / 'Other.lean').write_text('import Lean\n')
        self.table.write_text('module,wall_s,cpu_s,peak_mib\nLeft,9,1,1\nRight,1,9,1\nRoot,0,0,0\n')
        for column, expected in [('wall', ['Leaf', 'First']), ('cpu', ['Other'])]:
            with self.subTest(column=column):
                args = ['--time', column, '--missing', 'zero', 'Root']
                report = json.loads(subprocess.check_output([*self.cmd, *args]))
                lines = subprocess.check_output(
                    [*self.list_cmd, *args], text=True).splitlines()
                self.assertEqual(lines, expected)
                self.assertEqual(len(lines), report['critical_path_without_row'])

    def test_list_fully_measured_path_is_empty(self):
        self.table.write_text('module,wall_s,cpu_s,peak_mib\nLeaf,0,0,0\nRoot,1,1,1\n')
        self.assertEqual(subprocess.check_output(
            [*self.list_cmd, 'Root']), b'')

    def test_list_and_json_are_mutually_exclusive(self):
        self.assert_rejected('--list-missing-on-path', '--list-missing-on-path')

    def test_critical_path_follows_longest_successor_without_subtraction(self):
        self.table.write_text('module,wall_s,cpu_s,peak_mib\nLeaf,1e12,0,1\nRoot,0.1,0,1\n')
        report = json.loads(subprocess.check_output([*self.cmd, 'Root']))
        self.assertEqual(report['critical_path_tail'], ['Leaf', 'Root'])

    def test_completed_jobs_leave_no_residual_memory(self):
        src = self.table.parent / 'src'
        (src / 'Root.lean').write_text('import A\nimport B\nimport C\n')
        for name in 'ABC':
            (src / (name + '.lean')).write_text('import Std\n')
        self.table.write_text('module,wall_s,cpu_s,peak_mib\n'
                              'A,1,1,0.06\nB,1,1,0.47\nC,1,1,0.15\nRoot,1,1,1\n')
        report = json.loads(subprocess.check_output(
            [*self.cmd, '-w', '3', '--cap-gib', str(1/1024), 'Root']))
        self.assertEqual(report['over_cap'], [])
        self.assertTrue(report['fits_memory'])

    def test_workers_beyond_module_count_do_not_require_slots(self):
        workers = sys.maxsize + 1
        report = json.loads(subprocess.check_output(
            [*self.cmd, '--workers', str(workers), 'Root'], timeout=5))
        self.assertEqual(report['workers'], workers)
        self.assertEqual(report['makespan_s'], 8)

    def test_zero_duration_and_adjusted_peak(self):
        self.table.write_text('module,wall_s,cpu_s,peak_mib\nRoot,0,0,10\n')
        report = json.loads(subprocess.check_output(
            [*self.cmd, '--mem-add-mib', '-10', 'Root'], timeout=5))
        self.assertEqual(report['makespan_s'], 0)
        self.assertEqual(report['peak_sum_mib'], 0)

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
