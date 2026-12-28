"""Reduce the opening polynomial to the contribution of degree zero."""

from math import comb
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_rate_layout import decode
from late_direct_six import S, evaluate, limits, replay, reuse, tags


def check(deck, cells, pages):
    root = reuse(deck)[0]
    W = 16*root.radix
    count = peak = 0
    with patch.object(tags, "limits", limits):
        for (j, n), (amount, _) in cells.items():
            unit = 1 << (38*n-151)
            u = (16, 32, 64)[j]
            old, D = S.grid(u, 0)
            assert old == 0
            scale = D**n * 4 * W**(n+1)
            total = 0
            for k in range(n+1):
                acc = 0
                for o, s, tag, v in root.fine.get((0, k, 0, 0), ()):
                    key = (o, 3 if k <= 9 else 1, s, k-s, 0, 0, tag)
                    code = (pages[n][u, 1, 1][o, s] if s > 10 else
                            pages[n][u, 1, 0][tags.lift(n, 1, key)])
                    acc += v * unit * decode(code)
                raw = D**n * W**(n-k) * acc
                peak = max(peak, raw.bit_length())
                price = ((raw+scale-1)//scale+12+unit-1)//unit * unit
                total += comb(n, k)*(u-1)**(n-k)*price
                count += 1
            assert total == amount, (j, n)
    print("Opening terms", count, "largest bit length", peak)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    exact = replay.R.generate(verify=True)
    cells, pages, _ = evaluate(exact)
    check(exact, cells, pages)
