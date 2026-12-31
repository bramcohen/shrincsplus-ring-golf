"""Check a descending packed work list against the recursive menu schedule."""
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from warm_normal_2752 import g, schedule


def push(todo, r, d):
    if r <= 0:
        return todo
    shift = 6 * (r - 1)
    old = (todo >> shift) & 63
    return todo + (max(0, d + 1 - old) << shift)


def plan(q, j, cap, degree):
    levels = list(reversed(g.menu(j, False, 2)))

    @cache
    def live(i, r, d):
        if r <= 0:
            return True
        if i == len(levels):
            return False
        v = levels[i]
        a = g.code(q, j, v, r)
        if a == 0:
            return True
        if a == 1:
            return d > 0 and any(live(i, r - t, d - 1) for t in levels[i:])
        return any(live(i + 1, r - t*v, d - t) for t in range(min(d, (r+v-1)//v)+1))

    queue = push(0, cap, degree)
    rows = []
    pops = 0
    for i, v in enumerate(levels):
        pending = size = code = 0
        while queue:
            pops += 1
            r = (queue.bit_length() - 1) // 6 + 1
            shift = 6 * (r - 1)
            d = (queue >> shift) - 1
            queue &= (1 << shift) - 1
            a = g.code(q, j, v, r)
            if not a or not live(i, r, d):
                continue
            if a == 1:
                assert d > 0
                for t in levels[i:]:
                    queue = push(queue, r - t, d - 1)
            else:
                for t in range(min(d, (r+v-1)//v)+1):
                    pending = push(pending, r - t*v, d - t)
            code = (code << 14) + (r - 1 + 512*d)
            size += 1
        rows.append((size, code))
        queue = pending
    live.cache_clear()
    return rows, pops


def verify(q, j, cap, d):
    _, expected = schedule(q, j, d, [cap])
    rows, pops = plan(q, j, cap, d)
    for (size, code), row in zip(rows, expected, strict=True):
        assert size == len(row)
        assert code == sum((r - 1 + 512*k) << (14*i)
                           for i, (r, k) in enumerate(sorted(row.items())))
    return len(rows)*cap, pops, sum(n for n, _ in rows)


if __name__ == "__main__":
    for q in (6, 12, 20, 28):
        seeds = [(j, w - g.window(q, 7-j, w) - 2*q)
                 for j in range(4) for w in (512, 256)]
        seeds += [(j, g.invoice(q, j+25, q)) for j in range(5, 12)]
        checks = [verify(q, j, r, q) for j, r in seeds if r > 0]
        print(q, len(checks), *map(sum, zip(*checks)), flush=True)
