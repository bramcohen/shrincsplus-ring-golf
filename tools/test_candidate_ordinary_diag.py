"""Focused unit tests for one-sided generators.CandidateOrdinaryDiag."""
from fractions import Fraction
import unittest

from generators import CandidateOrdinaryDiag as diag
from generators import CandidateOrdinaryTables as ordinary


class OrdinaryDiagTest(unittest.TestCase):
    def test_published_aligned_diag_subtotal(self):
        means = ordinary.read_aligned()
        data = diag.assemble(dict.fromkeys(ordinary.PRODUCT, 0), means)
        prod_sum, aln_sum, total = diag.subtotals(data)
        self.assertEqual(prod_sum, 0)
        self.assertEqual(aln_sum, total)
        self.assertEqual(ordinary.nano(aln_sum), 133733789496)

    def test_row_encoding_and_rejection(self):
        diags = dict.fromkeys(ordinary.PRODUCT, Fraction(2, 6))
        means = dict.fromkeys(ordinary.ALIGNED, 0)
        data = diag.assemble(diags, means)
        parsed = dict(diag.read_rows(data))
        self.assertEqual(len(parsed), 84)
        self.assertEqual(parsed[6, 16], Fraction(1, 3))
        self.assertEqual(parsed[1, 16], 0)
        for bad in [data[:-1], data.replace(b"\n", b"\r\n"),
                    data.replace(b"1/3", b"2/6", 1), data.replace(b"1/3", b"0.3", 1),
                    data.replace(b"1 16 ", b"1 32 ", 1)]:
            with self.assertRaises(ValueError):
                list(diag.read_rows(bad))

    def test_threshold_bound_and_quota_diag(self):
        # Verify delta(kappa * theta, z) <= kappa * delta(theta, z) for kappa >= 1.
        def delta(theta, z):
            return min(z, 2 * theta) ** 2 / (4 * theta)

        for kappa in (Fraction(4, 3), Fraction(8, 5), Fraction(8, 7), Fraction(7, 4)):
            for z_num in range(0, 40):
                z = Fraction(z_num, 5)
                self.assertLessEqual(delta(kappa, z), kappa * delta(Fraction(1), z))
        for q, u in ordinary.PRODUCT:
            for seen in range(q + 1):
                weights = diag.quota_diag(q, u, seen)
                self.assertGreaterEqual(min(weights), 0)
                self.assertGreaterEqual(sum(weights), 1)
                self.assertLessEqual(sum(weights), 2)
