"""Focused unit tests for generators.CandidateOrdinaryDiag."""
from fractions import Fraction
import unittest

from generators import CandidateOrdinaryDiag as diag
from generators import CandidateOrdinaryTables as ordinary
from generators import CandidateProduct as product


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

    def test_convexity_bounds_point_mass_and_nonconvex_rejection(self):
        # Point mass Z = z0 < 2*beta_16: h(theta) = max(0, z0 - theta),
        # so exact clipped square is z0^2 / (4 * beta_16) <= fee <= z0.
        _, _, a_slot = ordinary.WIDTHS[16]
        two_beta = diag.TWO_B / product.unit_cap(a_slot)
        z0 = two_beta / 4
        unit0 = product.unit_cap(745)
        thetas = [Fraction(0)] + [(diag.C_BASE / unit0) * Fraction(1 << r, 1 << 16)
                                  for r in range(1, product.LANES)]
        lanes = [max(Fraction(0), z0 - th) for th in thetas]
        q_ub, fee_ub = diag.convexity_bounds(16, lanes)
        exact = z0 * z0 / (2 * two_beta)
        self.assertGreaterEqual(q_ub, exact)
        self.assertEqual(q_ub, fee_ub)
        self.assertLessEqual(fee_ub, z0)
        bad = lanes[:]
        bad[10] = bad[9] + Fraction(1, 10**6)
        with self.assertRaisesRegex(ValueError, "nonconvex"):
            diag.convexity_bounds(16, bad)
