"""Generate and check the repaired K = 5713 ordinary clipped-square column.

See docs/reduction/CandidateOrdinaryTables.md (clipped-square addendum).
Carries Moment.fee(theta, z) = delta(theta, z) + (z - 2*theta)_+ through the
convex backward Product recurrence (Alias29.paths / Alias29.quote) and takes
the root envelope delta(b, Z) <= min_{0 <= d <= 15} 1/(2 - 2^-d) * fee(2^-d*b, Z)
together with delta(b, Z) <= Z / 2 on lane 0 and the k > 8 scalar fallback.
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
MANIFEST = ROOT / "data/CandidateOrdinaryDiag.sha256"
B_CUT = Fraction(5713, 4002) * Fraction(78, 100)  # cutoff(5713) = 2561/2300

# Pack positive lanes 1..48 in 256-bit slots (142 bits max across all 40 cells before >> 68;
# lane monotonicity V[0] >= V[r] and acc_top + 2^68 <= 2^256 are asserted at every state).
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
    """Moment.fee(theta, x) = delta(theta, x) + max(0, x - 2*theta), with fee(0, x) = x."""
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
    """244-bit upward-rounded guard table for fee(theta, X) = delta(theta, X) + (X - 2*theta)_+."""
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
        # x -> fee(theta, x) is convex on [0, 1] with fee(theta, 0) = 0.
        return mean * fee_point(theta, Fraction(1))

    table = [[ceil(product.SCALE * upper(t, base * 2**r if r else 0)) for t in range(5)]
             for r in range(product.LANES)]
    for t in range(5):
        for r in range(product.LANES - 1):
            if table[r][t] < table[r + 1][t]:
                raise ValueError(f"nonmonotone guard fee at q={q}, k={k}, t={t}, lane={r}")
    return table


def product_cell_diag(q, u, survivors, packed_edges):
    """Evaluate one-sided dimensionless upper bound Q(q, u) on E[delta(beta_u, Z)]."""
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
        # Lane monotonicity V[0] >= V[r] implies every 256-bit lane slot is <= acc_top.
        if acc_top + (1 << 68) > (1 << STRIDE):
            raise OverflowError(f"256-bit slot overflow at q={q}, u={u}, state={key}: {acc_top.bit_length()} bits")
        out_top = -(-acc_top >> 68)
        out_panel = ((acc_panel + ROUND_68) >> 68) & OUT_PANEL_MASK
        res = (out_top, pad_panel(out_top, out_panel))
        visit_cache[key] = res
        return res

    diag = Fraction(0)
    for k in range(1, q + 1):
        prob = Fraction(comb(q, k) * (u - 1) ** (q - k), u**q)
        if k > 8:
            # delta(beta_u, z) <= z / 2 and values[0][k] / SCALE bounds E[Z | K_0 = k].
            diag += prob * Fraction(values[0][k], 2 * product.SCALE)
        else:
            top0, pad = visit(0, k, 0, 0, 0, 0)
            panel = (pad >> (STRIDE * 4)) & PANEL_MASK
            lanes = [top0] + [(panel >> (STRIDE * (r - 1))) & SLOT_MASK
                              for r in range(1, product.LANES)]
            for r in range(product.LANES - 1):
                if lanes[r] < lanes[r + 1]:
                    raise ValueError(f"nonmonotone root lanes at q={q}, u={u}, k={k}, r={r}")
            # Pointwise for all Z >= 0: delta(b, Z) <= Z / 2 and
            # delta(b, Z) <= 1 / (2 - 2^-d) * fee(2^-d * b, Z) for all 0 <= d <= 15.
            best = Fraction(lanes[0], 2)
            for d in range(16):
                lam = Fraction(1, 1 << d)
                mult = Fraction(1, 2 - lam)
                if u == 16:
                    fee_d = lanes[16 - d]
                else:
                    fee_d = (Fraction(15, 82) * lanes[16 - d]
                             + Fraction(67, 82) * lanes[17 - d])
                cand = mult * fee_d
                if cand < best:
                    best = cand
            diag += prob / (product.REFUND ** (q - k) * 2**172) * best
    return diag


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
    expected = (6857954827195, 133733789496, 6991688616691)
    for name, value, target in zip(("Product", "Aligned", "Ordinary"), totals, expected, strict=True):
        actual = ordinary.nano(value)
        if actual != target:
            raise ValueError(f"{name} diag: expected {target} billionths of a μG, got {actual}")
    digest = sha256(data).hexdigest()
    if MANIFEST.read_bytes() != f"{digest}  CandidateOrdinaryDiag.txt\n".encode("ascii"):
        raise ValueError(f"ordinary diag SHA-256 mismatch: got {digest}")


def generate():
    survivors, edges = product_rows.generate()
    packed_edges = pack_rank_edges(edges)
    diags = {
        (q, u): product_cell_diag(q, u, survivors, packed_edges)
        for q, u in sorted(ordinary.PRODUCT)
    }
    return assemble(diags, ordinary.read_aligned())


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--check", type=Path, help="verify an existing 84-row diag grid")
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
