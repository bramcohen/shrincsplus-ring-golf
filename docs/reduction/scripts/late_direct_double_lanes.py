"""Pack both the selection degree and the fresh count for the pooled ticks."""

from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeLateTicks as V
from late_direct_round_rates import quantized


def compare(n, j):
    width = 224+13*n
    stride = n+1
    prices = V.pool_table(j, n)
    nodes = {}
    stored = 0

    @cache
    def cons(tick, suffix):
        node = len(nodes)+1
        nodes[node] = tick, suffix
        return node

    @cache
    def walk(node, joins):
        nonlocal stored
        if not node:
            return sum(
                V.T.level(j, d, joins, r) << (width*(stride*d+r))
                for d in V.T.degrees(j) for r in range(stride-joins-d)
            )
        (idle, fresh, join, select), suffix = nodes[node]
        assert idle+fresh+join+select <= 8192
        v = walk(suffix, joins)
        z = idle*v + fresh*(v >> width) + select*(v >> (stride*width))
        if join:
            z += join*walk(suffix, joins+1)
        stored += z.bit_length()
        return z

    for (s, r), value in prices.items():
        node = 0
        for group, count in ((4, n-s-r), (0, r), (5, s)):
            for _ in range(count):
                node = cons(V.pooled(j, group), node)
        assert walk(node, 0) % (1 << width) == value
    size = walk.cache_info().misses
    walk.cache_clear()
    print(n, j, len(prices), size, stored, flush=True)


def main():
    exact = V.T.level

    @cache
    def level(j, d, a, r):
        x = exact(j, d, a, r)
        v = quantized(x, 16) if x else 0
        assert v < 2**224
        return v

    from unittest.mock import patch
    with patch.object(V.T, "level", level):
        for n in (20, 28):
            for j in (32, 35, 40, 43):
                compare(n, j)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
