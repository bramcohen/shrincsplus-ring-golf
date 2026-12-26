"""Generate and check the one-sided K = 5713 ordinary clipped-square column.

See docs/reduction/CandidateOrdinaryTables.md (clipped-square addendum).
Every step of the recurrence is an upward-rounded upper bound on
delta(theta, z) = min(z, 2*theta)^2 / (4*theta).
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import accumulate
from math import ceil, comb
from pathlib import Path
import re
import sys

from . import CandidateOrdinaryTables as ordinary
from . import CandidateProduct as product
from . import CandidateProductRows as product_rows

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "data/CandidateOrdinaryDiag.sha256"
B_CUT = Fraction(5713, 4002) * Fraction(78, 100)  # cutoff(5713) = 2561/2300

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


def rounded_diag_edge(shape, key, prefix):
    """One-sided 60-bit rank weights using delta(k*t, z) <= k * delta(t, z) at block 0."""
    k, m, a, b = key
    size = product_rows.SHAPES[shape][1]
    den = 2048 * size * (16 * size) ** k * (32768 * size) ** m
    i = k + m - a - b
    split, scale = [(0, 1)], 1
    if shape == 0 and i == 1:
        split = [(-4, 1)]
    elif shape == 0 and i >= 3:
        s = -1 if i <= 4 else -2
        # (2 / i) = kappa * 2^s with kappa = 2^(1 - s) / i >= 1.
        split, scale = [(s, 2 ** (1 - s))], i
    slots = [prefix[0] * scale] + [0] * 20
    for beta, (left, right) in enumerate(zip(prefix, prefix[1:])):
        if left != right:
            for shift, weight in split:
                slots[5 + beta - m + shift] += weight * (right - left)
    prior = 0
    row = []
    for value in accumulate(slots):
        top = -(-(value << 60) // (den * scale))
        row.append(top - prior)
        prior = top
    return row


def generate_diag_rows():
    """Build the 2,204 survivor rows and one-sided 60-bit rank-transition edges."""
    survivors, edges = {}, {}
    for shape in range(len(product_rows.SHAPES)):
        points = list(product_rows.corners(shape))
        unmarked = Counter()
        for coeff, full, windows in points:
            unmarked[product_rows.profile(product_rows.SHAPES[shape][2], full, windows,
                                          0, product_rows.RATES[0])] += coeff
        scalar = product_rows.survivors(unmarked, shape)
        folded = {}
        for role in range(1 if shape < 4 else 6):
            for key, prefix in product_rows.prefixes(shape, role, points, unmarked):
                index = (min(role, 2), *key)
                folded[index] = (list(map(max, folded[index], prefix))
                                 if index in folded else prefix)
        survivors.update({(shape, *key): row for key, row in scalar.items()})
        edges.update({(shape, *key): rounded_diag_edge(shape, key[1:], v)
                      for key, v in folded.items()})
    surv_digest = sha256(product_rows.serialized(survivors)).hexdigest()
    if (len(survivors) != 2204
            or surv_digest != "84227267bb6b98f5e797cc4e96b24f8b17296cd3182a81201e7c391e1e3692c0"):
        raise ValueError(f"survivor table mismatch: {len(survivors)} rows, {surv_digest}")
    packed = defaultdict(list)
    for (shape, role, k, m, a, b), weights in edges.items():
        all_w = sum(weights)
        shifts = [(i - 1, w) for i, w in enumerate(weights) if i and w]
        packed[shape, role, k, m].append((a, b, all_w, weights[0], shifts))
    return survivors, packed


def quota_diag(q, u, seen):
    """One-sided block-3 quota weights using delta(chi*t, z) <= (chi / 2^i) * delta(2^i*t, z)."""
    cap = q // 2
    pay = Fraction(1)
    weights = [Fraction(0)] * 4
    for a in range(4):
        last = pay
        remaining = q - 2 - 2 * a
        pay = (last * comb(remaining, 2) * product.REFUND / (16 * (u - 1) * (a + 1))
               if a < 3 and remaining >= 2 else Fraction(0))
        pairs = cap if a == 3 else min(cap, max(1, seen // 2) + a)
        chi = Fraction(16 * q, q + 30 * pairs)
        mass = min(1, last) - min(1, pay)
        for i in range(3):
            if chi <= 2 ** (i + 1):
                weights[i] += mass * (chi / 2**i)
                break
    if min(weights) < 0 or sum(weights) < 1:
        raise ValueError(f"invalid one-sided quota at {q}, {u}, {seen}")
    return weights


def guard_diag_inputs(q, u, k):
    """244-bit upward-rounded guard table for delta(theta, X) = min(X, 2*theta)^2 / (4*theta)."""
    means, tails = product.guard_laws()
    _, _, a_slot = ordinary.WIDTHS[u]
    unit = product.unit_cap(a_slot)
    base = (B_CUT / unit) * u * 2**44 * Fraction(k, q * 2**16)
    if k and 2 * base * 2 ** (product.LANES - 1) < 1:
        raise ValueError(f"top lane fails 2*theta_48 >= 1 at q={q}, u={u}, k={k}")

    def upper(t, theta):
        mean = means.get((k, t), Fraction(1))
        if not theta:
            return mean
        if (k, t) in tails:
            hist = tails[k, t]
            return (sum(n * min(Fraction(x, 1020), 2 * theta) ** 2 / (4 * theta)
                        for x, n in hist.items()) / hist.total())
        return mean / (4 * theta) if 2 * theta >= 1 else min(mean / 2, theta)

    return [[ceil(product.SCALE * upper(t, base * 2**r if r else 0)) for t in range(5)]
            for r in range(product.LANES)]


def offers_diag(q, u, j, k, x, y, h, w, radius):
    n = q - k - x - y - h
    _, alpha = product.block(j, u)
    drop = Fraction(0)
    terms = []
    for t, z in enumerate(product.selection(n, w, alpha)):
        if not z:
            continue
        for l in range(h + 1):
            m, rem = t + l, h - l
            if k + m > 8 or m > 4 or q - n + t > 9:
                drop += z * comb(h, l) * 4**l * product.GROWTH**rem * radius[j, k, m]
                continue
            if (t, l) == (1, 0):
                raw = [(0, (n - w) * alpha * product.REFUND), (1, w * alpha * product.REFUND)]
            else:
                factor = z * comb(h, l) * product.REFUND**m
                raw = [(2 if l == 1 else 0, factor * (4**l if l >= 2 else 1))]
            maximum = min(q, 9) - k - x - y - m
            if 3 <= j <= 9 and 0 < rem < maximum:
                chord = [(0, Fraction(maximum - rem, maximum)),
                         (maximum, Fraction(rem, maximum))]
            else:
                chord = [(rem, 1)]
            mix = quota_diag(q, u, min(q, q - n + w + t)) if j == 3 else (1,)
            for role, weight in raw:
                if weight:
                    for older, share in chord:
                        for shift, part in enumerate(mix):
                            if part:
                                terms.append((m, role, older, shift,
                                              ceil(2**20 * weight * share * part)))
    precision = 40 + 12 * (10 - j) + 80
    payment = ceil(drop * product.REFUND**n * product.GROWTH ** (2 * (x + y))
                   / 2 ** (244 - precision))
    return payment, terms


def product_cell_diag(q, u, survivors, packed_edges):
    """Evaluate one-sided dimensionless clipped-square upper bound Q(q, u) at root lane 16."""
    values, radius = product.scalar(q, u, survivors)
    guard_table = {k: guard_diag_inputs(q, u, k) for k in range(min(q, 8) + 1)}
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
            panel = sum(g[r] << (STRIDE * (r - 1)) for r in range(1, product.LANES))
            res = (g[0], pad_panel(g[0], panel))
            visit_cache[key] = res
            return res
        payment, terms = offers_diag(q, u, j, k, x, y, h, w, radius)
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

    diag = Fraction(0)
    for k in range(1, q + 1):
        prob = Fraction(comb(q, k) * (u - 1) ** (q - k), u**q)
        if k > 8:
            diag += prob * values[0][k] / product.SCALE
        else:
            _, pad = visit(0, k, 0, 0, 0, 0)
            panel = (pad >> (STRIDE * 4)) & PANEL_MASK
            lane16 = (panel >> (STRIDE * 15)) & SLOT_MASK
            diag += prob / (product.REFUND ** (q - k) * 2**172) * lane16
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
    expected = (4204241168416, 133733789496, 4337974957912)
    for name, value, target in zip(("Product", "Aligned", "Ordinary"), totals, expected, strict=True):
        actual = ordinary.nano(value)
        if actual != target:
            raise ValueError(f"{name} diag: expected {target} billionths of a μG, got {actual}")
    digest = sha256(data).hexdigest()
    if MANIFEST.read_bytes() != f"{digest}  CandidateOrdinaryDiag.txt\n".encode("ascii"):
        raise ValueError(f"ordinary diag SHA-256 mismatch: got {digest}")


def generate():
    survivors, packed_edges = generate_diag_rows()
    diags = {cell: product_cell_diag(*cell, survivors, packed_edges)
             for cell in sorted(ordinary.PRODUCT)}
    return assemble(diags, ordinary.read_aligned())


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
