"""Generate and check the K = 5713 pinned-bounds ordinary grid and ledger totals.

Emits 84 ASCII rows `q u F M0` at point2752 (ratio = 5713/4002):
  - F  bounds E[Moment.fee(width, Z_ord)] / Load.unitCap(t)  (ordFee0 / trueDirectFee),
  - M0 bounds E[Z_ord] / Load.unitCap(t)                     (ordMean / Load.linearFee),
where Z_ord = p.pre.amount (fun _ => 0) is the exact ordinary score before the
second-moment Cauchy-Schwarz relaxation of legacy Load.directFee (on the 44
aligned cells, trueDirectFee <= Load.directFee <= Load.linearFee reuses D(q, u)),
and checks all five pinned inequalities (mean, regular, high, total, hd) at the
proved (21150, 1150) funding instance (Uniform2752FinalPTopPoint36Cells, with
Tail2754.reducedHeavy +92 and R = 30980811/151000000000000 from forecast_5713).
"""
import argparse
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from math import ceil, comb
from pathlib import Path
import re
import subprocess
import sys

from . import CandidateOrdinaryTables as ordinary
from . import CandidateProduct as product
from . import CandidateProductRows as product_rows

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "data/CandidatePinnedBounds.sha256"

RATIO_5713 = Fraction(5713, 4002)   # s = 197/138 (Draw2754P.ratio point2752)
SCALE_2754 = Fraction(4379, 4002)   # Uniform2754.scale = 151/138
REL_5713 = RATIO_5713 / SCALE_2754  # f = 5713/4379 = 197/151
WIDTH = Fraction(78, 100)           # Moment.width = 39/50
B_CUT = RATIO_5713 * WIDTH          # cutoff(5713) = 2561/2300

# Fixed header reserve R from Uniform2752FinalPForecast.forecast_5713.
R_5713 = Fraction(30980811, 151000000000000)

# Carried conditional raw deep receipt bounds (docs/reduction/CandidateObligations.md):
# ell = F + 0.123 + Y + C + G + E + 9.199 = 4725.315544 (working forecast), D = 569.156.
RAW_DEEP_LOW_UG = Fraction(4725315544, 10**6)
RAW_DEEP_HIGH_UG = Fraction(569156, 10**3)

# Closing ledger parameters for the proved (cap, heavy) = (21150, 1150) instance
# (Uniform2752FinalPTopPoint36Cells with trueDirectFee and Tail2754.reducedHeavy +92):
# a + dd = 21048 <= 21150, dd = 1087 <= 1150.
PINNED_CAP = Fraction(21150)
PINNED_HEAVY = Fraction(1150)
PINNED_A = Fraction(19961)
PINNED_DD = Fraction(1087)

# Pack positive lanes 1..48 in 256-bit slots (142 bits max before >> 68; asserted < 2^256).
POS_LANES = product.LANES - 1
STRIDE = 256
SLOT_MASK = (1 << STRIDE) - 1
PANEL_ONES = sum(1 << (STRIDE * i) for i in range(POS_LANES))
PANEL_MASK = (1 << (STRIDE * POS_LANES)) - 1
OUT_PANEL_MASK = ((1 << (STRIDE - 68)) - 1) * PANEL_ONES
PAD_LO_ONES = sum(1 << (STRIDE * i) for i in range(4))
PAD_HI_ONES = sum(1 << (STRIDE * i) for i in range(15))
PAD_HI_SHIFT = STRIDE * (POS_LANES + 4)
ROUND_68 = ((1 << 68) - 1) * PANEL_ONES


def pad_panel(top, panel):
    """Pad lanes 1..48 with 4 low copies of lane 0 and 15 high copies of lane 48."""
    hi = (panel >> (STRIDE * (POS_LANES - 1))) & SLOT_MASK
    return (panel << (STRIDE * 4)) + PAD_LO_ONES * top + ((PAD_HI_ONES * hi) << PAD_HI_SHIFT)


def fee_point(theta, x):
    """Moment.fee(theta, x) = (x - min(x, 2*theta)) + min(x, 2*theta)^2 / (4*theta)."""
    if not theta:
        return x
    return x * x / (4 * theta) if x <= 2 * theta else x - theta


def pack_rank_edges(edges):
    """Index the 5,863 convex-secant rank rows for 256-bit panel shifts."""
    packed = defaultdict(list)
    for (shape, role, k, m, a, b), weights in edges.items():
        if any(w < 0 for w in weights):
            raise ValueError(f"negative rank weight at {(shape, role, k, m, a, b)}")
        all_w = sum(weights)
        shifts = [(i - 1, w) for i, w in enumerate(weights) if i and w]
        packed[shape, role, k, m].append((a, b, all_w, weights[0], shifts))
    return packed


def guard_fee_inputs(q, k):
    """244-bit upward-rounded guard table for Moment.fee(theta, X) on the 1020-target law."""
    means, tails = product.guard_laws()
    unit0 = product.unit_cap(745)
    base = (B_CUT / unit0) * 16 * 2**44 * Fraction(k, q * 2**16)

    def upper(t, theta):
        mean = means.get((k, t), Fraction(1))
        if not theta:
            return mean
        if (k, t) in tails:
            hist = tails[k, t]
            return (sum(n * fee_point(theta, Fraction(x, 1020))
                        for x, n in hist.items()) / hist.total())
        return mean * fee_point(theta, Fraction(1))

    table = [[ceil(product.SCALE * upper(t, base * 2**r if r else 0)) for t in range(5)]
             for r in range(product.LANES)]
    for t in range(5):
        for r in range(product.LANES - 1):
            if table[r][t] < table[r + 1][t]:
                raise ValueError(f"nonmonotone guard fee at q={q}, k={k}, t={t}, lane={r}")
    return table


def product_cell_fee_and_mean(q, u, survivors, packed_edges):
    """Evaluate dimensionless (F(q, u), M0(q, u)) on one Product band cell."""
    values, radius = product.scalar(q, u, survivors)
    guard_table = {k: guard_fee_inputs(q, k) for k in range(min(q, 8) + 1)}
    visit_cache = {}
    contract_cache = {}

    def visit(j, k, x, y, h, w):
        key = (j, k, x, y, h, w)
        cached = visit_cache.get(key)
        if cached is not None:
            return cached
        n = q - k - x - y - h
        if j == 11:
            dist = product.arrivals(h, w, n - w, True)
            den = 2**204 * (2048 * 39) ** (n + h)
            g = tuple(-(-sum(a * b for a, b in zip(dist, lane)) // den)
                      for lane in guard_table[k])
            if g[0] >= (1 << (STRIDE - 68)):
                raise OverflowError(f"guard slot overflow at q={q}, u={u}, state={key}")
            panel = sum(g[r] << (STRIDE * (r - 1)) for r in range(1, product.LANES))
            res = (g[0], pad_panel(g[0], panel))
            visit_cache[key] = res
            return res
        payment, terms = product.offers(q, u, j, k, x, y, h, w, radius)
        acc_top = payment
        acc_panel = payment * PANEL_ONES
        for m, role, older, shift, weight in terms:
            ckey = (j, k, x, y, m, role, older)
            cval = contract_cache.get(ckey)
            if cval is None:
                shape, _ = product.block(j, u)
                ctop = cpanel = 0
                for a, b, all_w, flat, shifts in packed_edges[shape, role, k, m]:
                    ntop, npad = visit(j + 1, k + m - a - b, y + b, a, x, older)
                    ctop += all_w * ntop
                    if flat:
                        cpanel += flat * ntop * PANEL_ONES
                    for s_idx, wt in shifts:
                        cpanel += wt * ((npad >> (STRIDE * s_idx)) & PANEL_MASK)
                cval = (ctop, cpanel, None)
                contract_cache[ckey] = cval
            ctop, cpanel, cpad = cval
            acc_top += weight * ctop
            if shift == 0:
                acc_panel += weight * cpanel
            else:
                if cpad is None:
                    cpad = pad_panel(ctop, cpanel)
                    contract_cache[ckey] = (ctop, cpanel, cpad)
                acc_panel += weight * ((cpad >> (STRIDE * (shift + 4))) & PANEL_MASK)
        if acc_top + (1 << 68) > (1 << STRIDE):
            raise OverflowError(f"256-bit slot overflow at q={q}, u={u}, state={key}")
        out_top = -(-acc_top >> 68)
        out_panel = ((acc_panel + ROUND_68) >> 68) & OUT_PANEL_MASK
        res = (out_top, pad_panel(out_top, out_panel))
        visit_cache[key] = res
        return res

    fee_sum = mean_sum = Fraction(0)
    for k in range(1, q + 1):
        prob = Fraction(comb(q, k) * (u - 1) ** (q - k), u**q)
        if k > 8:
            # Moment.fee(beta_u, z) <= z, and values[0][k] / SCALE bounds E[Z | K_0 = k].
            fallback = prob * Fraction(values[0][k], product.SCALE)
            fee_sum += fallback
            mean_sum += fallback
        else:
            top0, pad = visit(0, k, 0, 0, 0, 0)
            panel = (pad >> (STRIDE * 4)) & PANEL_MASK
            lane16 = (panel >> (STRIDE * 15)) & SLOT_MASK
            lane17 = (panel >> (STRIDE * 16)) & SLOT_MASK
            if not (top0 >= lane16 >= lane17):
                raise ValueError(f"nonmonotone root fee lanes at q={q}, u={u}, k={k}")
            root_fee = (lane16 if u == 16
                        else Fraction(15, 82) * lane16 + Fraction(67, 82) * lane17)
            scale_k = prob / (product.REFUND ** (q - k) * 2**172)
            fee_sum += scale_k * root_fee
            mean_sum += scale_k * top0
    return fee_sum, mean_sum


def read_lean_constants():
    """Read only the four expected statement forms, not proofs or later declarations."""
    def source(name):
        text = (ROOT / "src" / name).read_text(encoding="utf-8")
        # These sources use plain declarations. Skip ordinary comments; fail
        # closed on nested comments or strings rather than parsing Lean here.
        text = re.sub(r"--[^\n]*|/-(?:(?!/-).)*?-/", " ", text, flags=re.S)
        if "/-" in text or "-/" in text or '"' in text:
            raise ValueError(f"unsupported comment or string in {name}")
        return text

    def numerator(text, name, statement, unit=r"/10\^6"):
        # Match through := so e.g. '109 + 1' cannot be read as '109'.
        prefix = r"\s+".join(map(re.escape, f"theorem {name} {statement}".split()))
        matches = re.findall(rf"^[ \t]*{prefix}\s+([0-9]+){unit}\s*:=", text, re.M)
        if len(matches) != 1:
            raise ValueError(f"expected one matching theorem statement for {name}")
        return int(matches[0])

    low = source("Uniform2754PairedLowComplete.lean")
    high = source("Uniform2754PairedHighIntegrated.lean")
    tail = source("Uniform2754Tail.lean")
    paired_high = "(h : Budget.SliceChecks false) : largeBill (during (scaled bothRate)) * 10^6 ≤"
    low_bound = numerator(low, "primaryLowClosed", ": Ledger2754.charge (smallBill pairedRate) ≤")
    tight = numerator(high, "budgetThree", paired_high)
    coarse = numerator(high, "within109", paired_high, unit="")
    # Unlike the already scaled paired bills, reducedHeavy adds micro-units directly.
    heavy = numerator(tail, "reducedHeavy", ": actualHeavy.pooledCost ≤ largeBill coreHeavy +")
    return Fraction(low_bound, 10**6), Fraction(tight, 10**6), Fraction(coarse), Fraction(heavy)


def pinned_totals(ordinary_fee_ug, ordinary_mean_ug,
                  raw_deep_low_ug=RAW_DEEP_LOW_UG, raw_deep_high_ug=RAW_DEEP_HIGH_UG,
                  heavy_tail_ug=None):
    """Return exact (mean_lhs, regular_lhs, high_lhs_109, high_lhs_tight) in 10^0 (not 10^-6) units."""
    paired_low_2754_ug, both_tight_2754_ug, both_109_2754_ug, tail_ug = read_lean_constants()
    if heavy_tail_ug is None:
        heavy_tail_ug = tail_ug
    repair_scaled_ug = REL_5713 * paired_low_2754_ug + RATIO_5713 * raw_deep_low_ug
    mean_lhs = (repair_scaled_ug + ordinary_mean_ug) / 10**6
    regular_lhs = (repair_scaled_ug + ordinary_fee_ug) / 10**6 + R_5713
    high_tail = RATIO_5713 * (Fraction(heavy_tail_ug, 10**6) + Fraction(2, 10**16))
    high_deep = RATIO_5713 * (raw_deep_high_ug / 10**6)
    high_lhs_109 = REL_5713 * (both_109_2754_ug / 10**6) + high_deep + high_tail
    high_lhs_tight = REL_5713 * (both_tight_2754_ug / 10**6) + high_deep + high_tail
    return mean_lhs, regular_lhs, high_lhs_109, high_lhs_tight


def check(data):
    totals = ordinary.subtotals(data)
    expected = [
        (9445010844633, 27802602123923),
        (133733789496, 133733789496),
        (9578744634129, 27936335913419),
    ]
    for name, pair, target in zip(("Product", "Aligned", "Ordinary"), totals, expected, strict=True):
        actual = tuple(map(ordinary.nano, pair))
        if actual != target:
            raise ValueError(f"{name}: expected {target} billionths of a μG, got {actual}")

    ord_fee_ug, ord_mean_ug = totals[2]
    mean_lhs, reg_lhs, high_109, high_tight = pinned_totals(ord_fee_ug, ord_mean_ug)
    if not (R_5713 >= 0
            and mean_lhs <= Fraction(40000, 10**6)
            and reg_lhs <= PINNED_A / 10**6
            and high_tight <= high_109 <= PINNED_DD / 10**6
            and PINNED_A + PINNED_DD <= PINNED_CAP
            and PINNED_DD <= PINNED_HEAVY):
        raise ValueError("pinned 5713 ledger bounds failed at (21150, 1150)")

    digest = sha256(data).hexdigest()
    if MANIFEST.read_bytes() != f"{digest}  CandidatePinnedBounds.txt\n".encode("ascii"):
        raise ValueError(f"pinned bounds SHA-256 mismatch: got {digest}")


def generate():
    survivors, edges = product_rows.generate()
    packed = pack_rank_edges(edges)
    products = {
        (q, u): product_cell_fee_and_mean(q, u, survivors, packed)
        for q, u in sorted(ordinary.PRODUCT)
    }
    return ordinary.assemble(products, ordinary.read_aligned())


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--check", type=Path, help="verify an existing 84-row pinned-bounds grid")
    args = parser.parse_args()
    try:
        data = args.check.read_bytes() if args.check else generate()
        check(data)
    except (OSError, OverflowError, ValueError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))
    if not args.check:
        sys.stdout.buffer.write(data)


if __name__ == "__main__":
    main()
