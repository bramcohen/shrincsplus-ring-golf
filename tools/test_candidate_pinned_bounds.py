"""Focused unit tests for the K = 5713 pinned-bounds generator and ledger check."""
from fractions import Fraction
import unittest

from generators import CandidateOrdinaryTables as ordinary
from generators import CandidatePinnedBounds as pinned


class TestCandidatePinnedBounds(unittest.TestCase):
    def test_lean_constants_and_five_pinned_inequalities(self):
        low_2754, both_tight, both_109, wave_ug = pinned.read_lean_constants()
        self.assertEqual(low_2754, Fraction(2786815191, 10**6))
        self.assertEqual(both_tight, Fraction(108521734, 10**6))
        self.assertEqual(both_109, Fraction(109))
        self.assertEqual(wave_ug, Fraction(168))

        # Verify all five inequalities at the 10^-9-ceiled ordinary totals.
        ord_fee_ug = Fraction(9578744634129, 10**9)
        ord_mean_ug = Fraction(27936335913419, 10**9)
        mean_lhs, reg_lhs, high_109, high_tight = pinned.pinned_totals(ord_fee_ug, ord_mean_ug)

        self.assertGreaterEqual(pinned.R_5713, 0)
        self.assertEqual(pinned.R_5713, Fraction(30980811, 151000000000000))
        self.assertLessEqual(mean_lhs, Fraction(40000, 10**6))
        self.assertLessEqual(reg_lhs, pinned.PINNED_A / 10**6)
        self.assertLessEqual(high_tight, high_109)
        self.assertLessEqual(high_109, pinned.PINNED_DD / 10**6)
        self.assertLessEqual(pinned.PINNED_A + pinned.PINNED_DD, 21423)
        self.assertLessEqual(pinned.PINNED_DD, 1850)

        # Conservative high deep bound D = 1012.982 also closes with (a, dd) = (19961, 1829):
        _, _, high_cons_109, _ = pinned.pinned_totals(
            ord_fee_ug, ord_mean_ug, raw_deep_high_ug=Fraction(1012982, 10**3)
        )
        self.assertLessEqual(high_cons_109, Fraction(1829, 10**6))
        self.assertLessEqual(19961 + 1829, 21790)

    def test_aligned_fee_equals_aligned_mean(self):
        means = ordinary.read_aligned()
        self.assertEqual(len(means), 44)
        aln_sum = sum(ordinary.weight(u, q) * ordinary.aligned(u, q, means[q, u])
                      for q, u in sorted(ordinary.ALIGNED))
        self.assertEqual(ordinary.nano(aln_sum), 133733789496)


if __name__ == "__main__":
    unittest.main()
