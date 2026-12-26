"""Exact arithmetic and wire format of the candidate ordinary grid."""
from fractions import Fraction
import unittest

from generators import CandidateOrdinaryTables as ordinary
from generators import CandidateProduct as product
from generators import CandidateProductRows as rows


class ProductExamplesTest(unittest.TestCase):
    """Small worked examples from CandidateProductEquations §6, not a full grid run."""

    def test_top_survivors_and_rank_prefix_rounding(self):
        survivors, ranks = rows.tables(0)
        self.assertEqual(survivors[1, 0], [7547, 581])
        self.assertEqual(ranks[0, 1, 0, 1, 0], [8363224332245170] + [0]*20)
        self.assertEqual(ranks[0, 1, 0, 0, 0], [0]*6 + [
            1662228236170, 253836103564980, 341059798770205, 47278272904787] + [0]*11)
        self.assertEqual(ranks[0, 3, 0, 0, 0], [0]*4 + [
            890738541020, 20073452981660, 31925265590434, 16897462064021, 3589823795001,
            379683425560, 25140033489, 1351778605, 47034015, 946716] + [0]*7)

    def test_guard_keeps_interior_older_count(self):
        lane = product.guard(6, 1, 5, 0, 1)
        self.assertEqual((lane[0], lane[16]), (2850082920, 2850080452))
        # §2.3 radius in integer units of 2^-244, before reducing the fraction.
        radius = {(10, 1, 5): 85179462084376244336642326774768540091959780055316700735826}
        payment, terms = product.offers(6, 16, 10, 1, 0, 0, 1, 0, radius)
        self.assertEqual(payment, 17727886368735727990610)
        self.assertIn((0, 0, 1, 0, 1048576), terms)
        self.assertEqual(sorted(weight for *_, weight in terms), sorted([
            1048576, 1075463, 4301851, 4412155, 6618232, 6787930, 4525287, 4641320, 1160330]))

    def test_quota_and_lane_endpoints(self):
        for q, u in ordinary.PRODUCT:
            for seen in range(q+1):
                weights = product.quota(q, u, seen)
                self.assertGreaterEqual(min(weights), 0)
                self.assertEqual(sum(weights), 1)
        self.assertEqual(product.lane_indices(-4)[:6], [0, 0, 0, 0, 0, 1])
        self.assertEqual(product.lane_indices(3)[:2], [0, 4])
        self.assertEqual(product.lane_indices(3)[-4:], [48]*4)


class OrdinaryTablesTest(unittest.TestCase):
    def test_aligned_low_lane_first(self):
        pack = 5 + (7 << 160) + (11 << 320)
        self.assertEqual(ordinary.aligned(16, 2, pack),
                         Fraction(225 * 5 + 30 * 7 + 11, 256 * 2**244))
        with self.assertRaises(ValueError):
            ordinary.aligned(16, 2, pack + (1 << 480))

    def test_published_aligned_subtotal(self):
        means = ordinary.read_aligned()
        self.assertEqual(len(means), 44)
        data = ordinary.assemble(dict.fromkeys(ordinary.PRODUCT, (0, 0)), means)
        product, aligned, total = ordinary.subtotals(data)
        self.assertEqual(product, (0, 0))
        self.assertEqual(aligned, total)
        self.assertEqual(tuple(map(ordinary.nano, aligned)), (133733789496, 133733789496))

    def test_product_format(self):
        raw = "".join(f"{q} {u} 1/3 2\n" for q, u in sorted(ordinary.PRODUCT)).encode()
        self.assertEqual(ordinary.read_products(raw),
                         dict.fromkeys(ordinary.PRODUCT, (Fraction(1, 3), 2)))
        for bad in [raw[:-1], raw + raw, raw.replace(b"6 16 ", b"7 16 ", 1),
                    raw.replace(b"1/3", b"2/6", 1), raw.replace(b"1/3", b"0.5", 1)]:
            with self.assertRaises(ValueError):
                ordinary.read_products(bad)

    def test_grid_and_encoding(self):
        products = {(q, 16): (1, Fraction(2, 6)) for q in range(6, 28)}
        products.update({(q, 32): (1, Fraction(2, 6)) for q in range(9, 27)})
        grid = [(q, u) for q in range(1, 29) for u in (16, 32, 64)]
        means = {cell: 0 for cell in grid if cell not in products}
        data = ordinary.assemble(products, means)
        expected = "".join(f"{q} {u} " + ("1 1/3\n" if (q, u) in products else "0 0\n")
                           for q, u in grid)
        self.assertEqual(data, expected.encode("ascii"))
        for bad in [data[:-1], data.replace(b"\n", b"\r\n"),
                    data.replace(b"1/3", b"2/6", 1), data.replace(b"0 0", b"0 1", 1),
                    data.replace(b"1 16 ", b"1 32 ", 1)]:
            with self.assertRaises(ValueError):
                ordinary.subtotals(bad)
        del products[27, 16]
        with self.assertRaises(ValueError):
            ordinary.assemble(products, means)

    def test_round_after_summing(self):
        products = dict.fromkeys(ordinary.PRODUCT, (0, 0))
        means = dict.fromkeys(ordinary.ALIGNED, 0)
        # Two half-billionths make one; the aligned contribution is positive
        # but smaller than one billionth. Keep both columns distinct.
        half = Fraction(1, 2 * 10**9)
        for q, u in [(6, 16), (26, 32)]:
            value = half / ordinary.weight(u, q)
            products[q, u] = value, 2 * value
        means[1, 16] = 1 << 160
        data = ordinary.assemble(products, means)
        totals = ordinary.subtotals(data)
        self.assertEqual([tuple(map(ordinary.nano, pair)) for pair in totals],
                         [(1, 2), (1, 1), (2, 3)])
        with self.assertRaisesRegex(ValueError, "Product"):
            ordinary.check(data)
