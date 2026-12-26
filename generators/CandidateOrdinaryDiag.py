"""Generate and check the conditional K = 5713 ordinary clipped-square column.

See docs/reduction/CandidateOrdinaryTables.md (clipped-square addendum).
"""
import argparse
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from math import comb
from pathlib import Path
import re
import sys

from . import CandidateOrdinaryTables as ordinary
from . import CandidateProduct as product
from . import CandidateProductRows as product_rows

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "data/CandidateOrdinaryDiag.sha256"
C_BASE = Fraction(2**59 + 131, 131 * 2**52)
TWO_B = 2 * Fraction(5713, 4002) * Fraction(78, 100)  # 2 * cutoff(5713) = 2561/1150

# Pack positive lanes 1..48 in 256-bit slots (p_1 + 80 = 240 bits max before >> 68).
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


def index_packed_edges(rows):
    edges = defaultdict(list)
    for (shape, role, k, m, a, b), weights in rows.items():
        all_w = sum(weights)
        shifts = [(i - 1, w) for i, w in enumerate(weights) if i and w]
        edges[shape, role, k, m].append((a, b, all_w, weights[0], shifts))
    return edges


def product_lanes(q, u, survivors, packed_edges):
    """Evaluate all 49 root values (L_0, ..., L_48) of CandidateProduct at (q, u)."""
    values, radius = product.scalar(q, u, survivors)
    visit_cache = {}
    contract_cache = {}

    def visit(j, k, x, y, h, w):
        key = (j, k, x, y, h, w)
        cached = visit_cache.get(key)
        if cached is not None:
            return cached
        if j == 11:
            g = product.guard(q, k, q - k - x - y - h, h, w)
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
        out_top = -(-acc_top >> 68)
        out_panel = ((acc_panel + ROUND_68) >> 68) & OUT_PANEL_MASK
        res = (out_top, pad_panel(out_top, out_panel))
        visit_cache[key] = res
        return res

    lanes = [Fraction(0)] * product.LANES
    for k in range(1, q + 1):
        prob = Fraction(comb(q, k) * (u - 1) ** (q - k), u**q)
        if k > 8:
            fallback = prob * values[0][k] / product.SCALE
            lanes = [v + fallback for v in lanes]
        else:
            top, pad = visit(0, k, 0, 0, 0, 0)
            panel = (pad >> (STRIDE * 4)) & PANEL_MASK
            factor = prob / (product.REFUND ** (q - k) * 2**172)
            lanes[0] += factor * top
            for r in range(1, product.LANES):
                lanes[r] += factor * ((panel >> (STRIDE * (r - 1))) & SLOT_MASK)
    product.guard.cache_clear()
    return lanes


def convexity_bounds(u, lanes):
    """Return dimensionless (quoteDiag, fee) from the 49 root lanes at width u."""
    _, _, a_slot = ordinary.WIDTHS[u]
    two_beta = TWO_B / product.unit_cap(a_slot)
    unit0 = product.unit_cap(745)
    thetas = [Fraction(0)] + [(C_BASE / unit0) * Fraction(16, u) * Fraction(1 << r, 1 << 16)
                              for r in range(1, product.LANES)]
    slopes = [(lanes[i + 1] - lanes[i]) / (thetas[i + 1] - thetas[i])
              for i in range(product.LANES - 1)]
    if any(slopes[i + 1] < slopes[i] for i in range(len(slopes) - 1)):
        raise ValueError(f"nonconvex 49-lane profile at u={u}")
    m = max(i for i, th in enumerate(thetas) if th <= two_beta)
    if not 1 <= m < product.LANES - 1:
        raise ValueError(f"2*beta out of lane range at u={u}: m={m}")
    t_lo, t_hi = thetas[m], thetas[m + 1]
    alpha = (two_beta - t_lo) / (t_hi - t_lo)
    h_ub = (1 - alpha) * lanes[m] + alpha * lanes[m + 1]
    h_lb = max(Fraction(0), lanes[m] + slopes[m - 1] * (two_beta - t_lo))
    area = sum((thetas[i + 1] - thetas[i]) * (lanes[i] + lanes[i + 1]) / 2 for i in range(m))
    area += (two_beta - t_lo) * (lanes[m] + h_ub) / 2
    fee = area / two_beta
    diag = fee - h_lb
    if not 0 <= diag <= fee <= lanes[0]:
        raise ValueError(f"invalid convexity bounds at u={u}")
    return diag, fee


def assemble(diags, means):
    if diags.keys() != ordinary.PRODUCT or means.keys() != ordinary.ALIGNED:
        raise ValueError("expected the 40 Product cells and 44 aligned cells")
    lines = []
    for q, u in ordinary.GRID:
        val = diags[q, u] if (q, u) in ordinary.PRODUCT else ordinary.aligned(u, q, means[q, u])
        if type(val) not in (int, Fraction) or val < 0:
            raise ValueError(f"expected nonnegative rational at q={q}, u={u}")
        lines.append(f"{q} {u} {val}\n")
    return "".join(lines).encode("ascii")


def read_rows(data):
    rows = data.decode("ascii").splitlines(keepends=True)
    if len(rows) != len(ordinary.GRID):
        raise ValueError(f"expected {len(ordinary.GRID)} rows, got {len(rows)}")
    number = r"([0-9]+(?:/[1-9][0-9]*)?)"
    for (q, u), line in zip(ordinary.GRID, rows):
        match = re.fullmatch(rf"{q} {u} {number}\n", line)
        if not match:
            raise ValueError(f"invalid or misplaced row for q={q}, u={u}")
        val = Fraction(match.group(1))
        if line != f"{q} {u} {val}\n":
            raise ValueError(f"noncanonical row for q={q}, u={u}")
        yield (q, u), val


def subtotals(data):
    prod_sum = aln_sum = Fraction(0)
    for (q, u), val in read_rows(data):
        w = ordinary.weight(u, q)
        if (q, u) in ordinary.PRODUCT:
            prod_sum += w * val
        else:
            aln_sum += w * val
    return prod_sum, aln_sum, prod_sum + aln_sum


def check(data):
    totals = subtotals(data)
    expected = (2003438238316, 133733789496, 2137172027811)
    for name, value, target in zip(("Product", "Aligned", "Ordinary"), totals, expected, strict=True):
        actual = ordinary.nano(value)
        if actual != target:
            raise ValueError(f"{name} diag: expected {target} billionths of a μG, got {actual}")
    digest = sha256(data).hexdigest()
    if MANIFEST.read_bytes() != f"{digest}  CandidateOrdinaryDiag.txt\n".encode("ascii"):
        raise ValueError(f"ordinary diag SHA-256 mismatch: got {digest}")


def generate():
    survivors, edges = product_rows.generate()
    packed_edges = index_packed_edges(edges)
    prod_rows = {}
    diags = {}
    prod_fee = Fraction(0)
    for q, u in sorted(ordinary.PRODUCT):
        lanes = product_lanes(q, u, survivors, packed_edges)
        excess = lanes[16] if u == 16 else Fraction(15 * lanes[16] + 67 * lanes[17], 82)
        prod_rows[q, u] = (excess, lanes[0])
        diag, fee = convexity_bounds(u, lanes)
        diags[q, u] = diag
        prod_fee += ordinary.weight(u, q) * fee
    prod_digest = sha256(product_rows.serialized(prod_rows)).hexdigest()
    if prod_digest != "48ce97c8f19cf7dac3ed8858c6c1cec7637ed0bf68e5ae46e67c020a2a25ce5e":
        raise ValueError(f"Product SHA-256 mismatch: got {prod_digest}")
    if ordinary.nano(prod_fee) != 9483826936630:
        raise ValueError(f"Product fee: expected 9483826936630 billionths of a μG, got {ordinary.nano(prod_fee)}")
    means = ordinary.read_aligned()
    aln_fee = sum(ordinary.weight(u, q) * ordinary.aligned(u, q, means[q, u]) for q, u in ordinary.ALIGNED)
    if ordinary.nano(prod_fee + aln_fee) != 9617560726126:
        raise ValueError("Ordinary fee subtotal mismatch")
    return assemble(diags, means)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--check", type=Path, help="verify an existing diag table without regenerating it")
    args = parser.parse_args()
    try:
        data = args.check.read_bytes() if args.check else generate()
        check(data)
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
    if not args.check:
        sys.stdout.buffer.write(data)


if __name__ == "__main__":
    main()
