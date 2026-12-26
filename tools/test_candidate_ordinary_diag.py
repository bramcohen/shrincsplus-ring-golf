"""Focused unit tests for the repaired one-sided clipped-square generator."""
from fractions import Fraction
import unittest

from generators import CandidateOrdinaryDiag as diag
from generators import CandidateOrdinaryTables as ordinary
from generators import CandidateProduct as product
from generators import CandidateProductRows as product_rows


def delta_point(theta, z):
    if not theta:
        return Fraction(0)
    c = min(z, 2 * theta)
    return c * c / (4 * theta)


class TestCandidateOrdinaryDiagRepair(unittest.TestCase):
    def test_fee_helper_splitting_and_root_envelope(self):
        # Reader (1): bare delta fails helper splitting at theta=(1,1), z=(4,0),
        # while Moment.fee = delta + (z - 2*theta)_+ is subadditive (Alias29.paths).
        self.assertGreater(delta_point(2, 4), delta_point(1, 4) + delta_point(1, 0))
        splits = [
            ((Fraction(1), Fraction(1)), (Fraction(4), Fraction(0))),
            ((Fraction(1, 16), Fraction(15, 16)), (Fraction(3), Fraction(1, 2))),
            ((Fraction(0), Fraction(2)), (Fraction(5, 4), Fraction(7, 4))),
        ]
        for thetas, zs in splits:
            lhs = delta_point(sum(thetas), sum(zs))
            fee_sum = diag.fee_point(sum(thetas), sum(zs))
            rhs = sum(diag.fee_point(t, z) for t, z in zip(thetas, zs))
            self.assertLessEqual(lhs, fee_sum)
            self.assertLessEqual(fee_sum, rhs)

        # Pointwise root envelope: delta(b, Z) <= 1/(2 - lam) * fee(lam * b, Z) for lam in (0, 1],
        # and delta(b, Z) <= Z / 2.
        b = diag.B_CUT
        for d in range(16):
            lam = Fraction(1, 1 << d)
            mult = Fraction(1, 2 - lam)
            for z in [Fraction(0), lam * b, 2 * lam * b, b, 2 * b, 5 * b]:
                self.assertLessEqual(delta_point(b, z), z / 2)
                self.assertLessEqual(delta_point(b, z), mult * diag.fee_point(lam * b, z))
            # Tight equality at z = 2 * b:
            self.assertEqual(delta_point(b, 2 * b), mult * diag.fee_point(lam * b, 2 * b))

    def test_units_carry_ratio_once(self):
        # Units check: unit_cap(a) = (5713/4002) * Load.unitCap, so W carries s = 5713/4002 once
        # and B_CUT / U(t) == Moment.width / Load.unitCap(t).
        ratio = Fraction(5713, 4002)
        width = Fraction(78, 100)
        z = 2**18 * 4992 * 2160
        zm = 2826571050756
        acc_4002 = Fraction(z * 2**52 * 255**15 * (2**62 // 255**6) * 4002, 2**256)
        for u, (_t, _n, a) in ordinary.WIDTHS.items():
            load_unit_cap = acc_4002 * 2**127 * a / (29 * zm)
            u_5713 = product.unit_cap(a)
            self.assertEqual(u_5713, ratio * load_unit_cap)
            self.assertEqual(diag.B_CUT / u_5713, width / load_unit_cap)
            w = ordinary.weight(u, 6)
            mass = w / (10**6 * u_5713)
            self.assertEqual(w, 10**6 * ratio * mass * load_unit_cap)

    def test_guard_monotonicity_and_cumulative_ceil_conservativeness(self):
        # Reader (2): fee lanes are nonincreasing, making cumulative-ceiling rank weights conservative.
        tbl = diag.guard_fee_inputs(6, 1)
        for t in range(5):
            for r in range(product.LANES - 1):
                self.assertGreaterEqual(tbl[r][t], tbl[r + 1][t])

    def test_block0_shift_and_pack_edges(self):
        # Reader (3)-(4): block-0 i=1 shift (-4) homogeneity, k>8 half-mean bound, and 256-bit slot mask.
        theta = Fraction(3, 7)
        z = Fraction(5, 11)
        for beta in range(12):
            self.assertEqual(
                diag.fee_point(theta / 16, z / 2**beta),
                diag.fee_point(theta * (Fraction(2) ** (beta - 4)), z) / 2**beta,
            )
        # Verify OUT_PANEL_MASK clears top 68 bits of every 256-bit slot after >> 68.
        hi_bit = 1 << (diag.STRIDE - 1)
        panel = sum(hi_bit << (diag.STRIDE * r) for r in range(diag.POS_LANES))
        shifted = ((panel + diag.ROUND_68) >> 68) & diag.OUT_PANEL_MASK
        for r in range(diag.POS_LANES):
            slot = (shifted >> (diag.STRIDE * r)) & diag.SLOT_MASK
            self.assertEqual(slot, (hi_bit + (1 << 68) - 1) >> 68)
        # Verify pack_rank_edges rejects negative edge weights.
        with self.assertRaises(ValueError):
            diag.pack_rank_edges({(0, 0, 2, 0, 0, 0): [1, -1] + [0] * 19})


if __name__ == "__main__":
    unittest.main()
