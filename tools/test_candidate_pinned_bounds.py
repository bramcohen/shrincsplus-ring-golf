"""Focused unit tests for the K = 5713 pinned-bounds generator and (21150, 1150) check."""
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from generators import CandidateOrdinaryTables as ordinary
from generators import CandidatePinnedBounds as pinned


class TestCandidatePinnedBounds(unittest.TestCase):
    def test_lean_constants_and_five_pinned_inequalities_21150(self):
        low_2754, both_tight, both_109, tail_ug = pinned.read_lean_constants()
        self.assertEqual(low_2754, Fraction(2786815191, 10**6))
        self.assertEqual(both_tight, Fraction(108521734, 10**6))
        self.assertEqual(both_109, Fraction(109))
        self.assertEqual(tail_ug, Fraction(92))

        # Verify all five inequalities at the 10^-9-ceiled trueDirectFee / linearFee totals.
        ord_fee_ug = Fraction(9578744634129, 10**9)
        ord_mean_ug = Fraction(27936335913419, 10**9)
        mean_lhs, reg_lhs, high_109, high_tight = pinned.pinned_totals(ord_fee_ug, ord_mean_ug)

        self.assertGreaterEqual(pinned.R_5713, 0)
        self.assertEqual(pinned.R_5713, Fraction(30980811, 151000000000000))
        self.assertEqual(reg_lhs * 10**6, Fraction(207966237653896051, 10419000000000))
        self.assertLessEqual(mean_lhs, Fraction(40000, 10**6))
        self.assertLessEqual(reg_lhs, pinned.PINNED_A / 10**6)
        self.assertLessEqual(high_tight, high_109)
        self.assertLessEqual(high_109, pinned.PINNED_DD / 10**6)
        self.assertEqual((pinned.PINNED_A, pinned.PINNED_DD), (Fraction(19961), Fraction(1087)))
        self.assertLessEqual(pinned.PINNED_A + pinned.PINNED_DD, pinned.PINNED_CAP)
        self.assertLessEqual(pinned.PINNED_DD, pinned.PINNED_HEAVY)

        # Full-budget integer split (20000, 1150) at (21150, 1150) also closes:
        self.assertLessEqual(reg_lhs, Fraction(20000, 10**6))
        self.assertLessEqual(high_109, Fraction(1150, 10**6))

        # Looser +168 heavy tail (Alias29ContactsWaveBill) closes at (19961, 1195) <= 21423:
        _, _, high_168, _ = pinned.pinned_totals(ord_fee_ug, ord_mean_ug, heavy_tail_ug=168)
        self.assertLessEqual(high_168, Fraction(1195, 10**6))
        self.assertLessEqual(19961 + 1195, 21423)

    def test_read_only_complete_named_bounds(self):
        low = "Uniform2754PairedLowComplete.lean"
        high = "Uniform2754PairedHighIntegrated.lean"
        tail = "Uniform2754Tail.lean"
        expected = pinned.read_lean_constants()
        sources = {name: (pinned.ROOT / "src" / name).read_text(encoding="utf-8")
                   for name in (low, high, tail)}
        with TemporaryDirectory() as tmp, patch.object(pinned, "ROOT", Path(tmp)):
            src = Path(tmp) / "src"
            src.mkdir()
            for name, text in sources.items():
                (src / name).write_text(text, encoding="utf-8")
            for name, original, replacement in [
                (low, "2786815191/10^6 :=", "2786815191/10^6 + 1 :="),
                (high, "108521734/10^6 :=", "108521734/10^6 + 1 :="),
                (high, "≤ 109 :=", "≤ 109 + 1000 :="),
                (tail, "92/10^6 :=", "92/10^6 + 1 :="),
                (high, "theorem budgetThree ", "theorem budgetThreeOther "),
                (low, "smallBill pairedRate) ≤", "smallBill otherRate) ≤"),
            ]:
                with self.subTest(name=name, original=original):
                    self.assertEqual(sources[name].count(original), 1)
                    changed = sources[name].replace(original, replacement)
                    (src / name).write_text(changed, encoding="utf-8")
                    with self.assertRaises(ValueError):
                        pinned.read_lean_constants()
                (src / name).write_text(sources[name], encoding="utf-8")

            comments = "-- within109 and budgetThree\n/-\n" + sources[high] + "\n-/\n"
            (src / high).write_text(comments + sources[high], encoding="utf-8")
            self.assertEqual(pinned.read_lean_constants(), expected)
            (src / high).write_text(sources[high] * 2, encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "budgetThree"):
                pinned.read_lean_constants()

    def test_aligned_fee_equals_aligned_mean(self):
        means = ordinary.read_aligned()
        self.assertEqual(len(means), 44)
        aln_sum = sum(ordinary.weight(u, q) * ordinary.aligned(u, q, means[q, u])
                      for q, u in sorted(ordinary.ALIGNED))
        self.assertEqual(ordinary.nano(aln_sum), 133733789496)


if __name__ == "__main__":
    unittest.main()
