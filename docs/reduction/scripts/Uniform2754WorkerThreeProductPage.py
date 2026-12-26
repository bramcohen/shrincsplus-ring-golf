"""Direct componentwise recurrence, with both placements of the quota clamp."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeProductGuard as G
import Uniform2754WorkerThreeProductScalar as S
import Uniform2754WorkerThreeProductSelection as M


def index(rows):
    groups = defaultdict(list)
    for (shape, role, k, m, a, b), row in rows.items():
        terms = [(idx - 5, v) for idx, v in enumerate(row) if idx and v]
        groups[shape, role, k, m].append((a, b, row[0], terms))
    return groups


def evaluators(q, u, values, radii, groups):
    @cache
    def terms(j, k, blocked, h, w):
        return M.offers(q, u, j, k, blocked, h, w, radii)

    @cache
    def rank(excess, early, j, k, x, y, m, role, old):
        shape = S.shape_rate(u, j)[0]
        # At block 3 allow r+v to reach 51 until the rank shift has been added.
        lanes = 52 if j == 3 else 49
        out = [0] * lanes
        for a, b, flat, edges in groups[shape, role, k, m]:
            nxt = page(excess, early, j + 1, k + m - a - b, y + b, a, x, old)
            if flat:
                fee = nxt[0] * flat
                out = [z + fee for z in out]
            for delta, factor in edges:
                idx = shifts(lanes, delta)
                out = [z + factor * nxt[r] for z, r in zip(out, idx)]
        return out

    @cache
    def page(excess, early, j, k, x, y, h, w):
        if j == 11:
            return G.terminal(q, k, h, w, q - k - x - y - h - w, excess)
        price, items = terms(j, k, x + y, h, w)
        v = [price] * 49
        for m, role, rem, shift, weight in items:
            r = rank(excess, early and j < 3, j, k, x, y, m, role, rem)
            pick = inputs(early, shift)
            v = [a + weight * r[b] for a, b in zip(v, pick)]
        out = tuple(-(-a >> 68) for a in v)
        assert all(x >= y for x, y in zip(out, out[1:]))
        return out

    def roots(excess):
        mean = pre = both = Q(0)
        changed = gap = 0
        for k in range(1, q + 1):
            p = Q(comb(q, k) * (u - 1) ** (q - k), u**q)
            if k > 8:
                add = p * values[0][k] / 2**244
                mean += add
                pre += add
                both += add
                continue
            v = page(excess, True, 0, k, 0, 0, 0, 0)
            w = page(excess, False, 0, k, 0, 0, 0, 0)
            assert v[0] == w[0]
            diffs = [a - b for a, b in zip(v, w)]
            assert min(diffs) >= 0
            # At entry to block 3 the first three rank shifts total at most 8+8+11.
            assert not any(diffs[:19])
            changed += sum(bool(d) for d in diffs)
            gap = max(gap, max(diffs))
            scale = p * Q(39, 40) ** (q - k) / 2**172
            mean += scale * v[0]

            def quote(a):
                return a[16] if u == 16 else Q(15 * a[16] + 67 * a[17], 82)

            pre += scale * quote(v)
            both += scale * quote(w)
        count = page.cache_info().currsize
        rank.cache_clear()
        page.cache_clear()
        G.terminal.cache_clear()
        return [pre, mean, both, changed, gap, count]

    return roots


@cache
def shifts(lanes, delta):
    return [0] + [max(0, min(i + delta, 48)) for i in range(1, lanes)]


@cache
def inputs(early, shift):
    return [0] + [min(48 if early else 51, i + shift) for i in range(1, 49)]
