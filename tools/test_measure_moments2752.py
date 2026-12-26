"""Check the moment calculation and honest-run accounting without running the full signer."""
import json
import math
from pathlib import Path
import unittest
from unittest.mock import patch

import measure_moments2752 as moments


class MomentTest(unittest.TestCase):
    def test_price(self):
        for budget in moments.BUDGETS.values():
            counts = [0, budget, budget * 2]
            result = moments.measure(counts, budget)
            log_mean = math.log2((1 + 2**16 + 2**32) / 3)
            self.assertAlmostEqual(result['log2_moment'], log_mean)
            self.assertAlmostEqual(result['equivalent'], budget * log_mean / 16)
            self.assertGreater(result['excess'], 0)
            self.assertAlmostEqual(result['largest_share'], 2**32 / (1 + 2**16 + 2**32))
            self.assertEqual(moments.measure([budget, budget], budget)['se'], 0)
            self.assertIsNone(moments.measure([budget], budget)['se'])
            extreme = moments.measure([0, budget * 1024], budget)
            self.assertAlmostEqual(extreme['log2_moment'], 16 * 1024 - 1)

    def test_derivation(self):
        keys = list(moments.KEYS.values())
        cases = [moments.inputs(bytes(32), key, i) for key in keys for i in (0, 1)]
        self.assertEqual(len({b for pair in cases for b in pair}), 2 * len(cases))
        self.assertNotEqual(cases[0], moments.inputs(bytes([1])*32, keys[0], 0))

    def simulate(self, fail=None, reason='halt-nonzero', fixed=False):
        calls = []

        def command(cmd):
            calls.append(cmd)
            kind = cmd[1]
            if kind != fail and kind != 'verify':
                cmd[cmd.index('--out')+1].write_bytes(bytes(16 if kind == 'keygen' else 2752))
            return json.dumps(dict(program=kind, reason=reason if kind == fail else 'success',
                                   cycles=2000, compressions=len(calls)*5))

        with patch.object(moments.subprocess, 'check_output', side_effect=command):
            row = moments.trial('runner', Path('images'), bytes(32), 'sequence', 0, fixed)
        return row, calls

    def test_consistent_answers(self):
        _, calls = self.simulate()
        self.assertEqual([cmd[1] for cmd in calls], ['keygen', 'sign', 'verify'])
        msg, oracle = moments.inputs(bytes(32), moments.KEYS['sequence'], 0)
        for cmd in calls:
            self.assertEqual(cmd[cmd.index('--oracle-seed')+1], oracle.hex())
            if cmd[1] != 'keygen':
                self.assertEqual(cmd[cmd.index('--message')+1], msg.hex())
        _, calls = self.simulate(fixed=True)
        for cmd in calls:
            self.assertNotIn('--oracle-seed', cmd)

    def test_failed_and_unreached_programs(self):
        failed, calls = self.simulate('keygen')
        self.assertEqual(len(calls), 1)
        unsigned, calls = self.simulate('sign')
        self.assertEqual(len(calls), 2)
        rejected, _ = self.simulate('verify')
        good, _ = self.simulate()
        good['key'] = 'zero'
        a, b = moments.per_key([failed, good, unsigned, rejected])
        self.assertEqual((a['accepted'], a['trials'], b['accepted']), (0, 3, 1))
        self.assertEqual(a['keygen']['mean'], 5)
        self.assertEqual(a['sign']['mean'], 20/3)
        self.assertEqual(b['sign']['mean'], 10)
        with self.assertRaises(ValueError):
            self.simulate('sign', 'step-limit')


if __name__ == '__main__':
    unittest.main()
