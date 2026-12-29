"""Regression tests for collecting initial counts for a D1 anchor."""
import sys
import unittest
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from d1_anchors_2752 import compute, seed


class AnchorCounts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.seeds = seed(16, 4)

    def test_collect_before_rounding(self):
        # Date nine includes a closing transition. Separate roundings
        # cost one unit more than rounding once at common destinations.
        def run(initial):
            return compute(16, 4, 8, initial, self.seeds, range(5))

        together = run(None)
        separate = sum((run(i) for i in range(5)), Counter())
        self.assertEqual(len(together), 11)
        self.assertEqual(sum(together.values()),
                         10932459500378646790997620443658205486582348186803397909794350506015208069)
        self.assertEqual(together - separate, Counter())
        self.assertEqual(sum((separate - together).values()), 1)

    def test_single_count_and_index_filter(self):
        for c in range(5):
            only = [row if i == c else [0]*5 for i, row in enumerate(self.seeds)]
            for indices in (range(5), [0], []):
                self.assertEqual(compute(16, 4, 8, None, only, indices),
                                 compute(16, 4, 8, c, self.seeds, indices))


if __name__ == '__main__':
    unittest.main()
