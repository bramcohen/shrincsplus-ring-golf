"""Check all nonempty slots with at most one intermediate missing row."""

from collections import Counter
from functools import cache
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_rate_layout import decode
from late_direct_rounded_pool import evaluate, replay
from late_direct_six import I, advance, limits, reuse, tags


def check(deck, pages, bills):
    counts = Counter()
    rates = reuse(deck)

    def invoice(n, b, _deck):
        unit = 1 << (38*n-151)

        def base(i, k, r):
            return unit*decode(bills[n, b, 1][i, k, r])

        def fine(i, age, k, x, y, z, t):
            v = base(i, k, x+y+z)
            q = i, k, x, y, z, t
            data = bills[n, b, 0]
            if age == 3 and q in data:
                assert k <= 3 and x <= 5 and k+x+y+z <= 8
                return min(v, unit*decode(data[q]))
            return v

        return fine, lambda i, k: base(i, k, n-k)

    def frame(n, u, b, following):
        unit = 1 << (38*n-151)

        def fill(back):
            def read(kind):
                table = pages[n][u, b, kind]

                @cache
                def value(*q):
                    if not kind:
                        q = tags.lift(n, b, q)
                    if q in table:
                        return decode(table[q])*unit
                    assert back is not None
                    counts["fallback"] += 1
                    return back[kind](*q)

                return value

            return read(0), read(1)

        raw = advance(n, u, b, rates, following[1] if following else None)
        for kind, f in enumerate(raw):
            for q, v in pages[n][u, b, kind].items():
                assert f(*q) <= decode(v)*unit, (n, u, b, kind, q)
                counts[kind] += 1
        return fill(None), fill(advance(n, u, b, rates, following[0] if following else None))

    with patch.object(tags, "limits", limits), patch.object(I, "book", invoice):
        for n in range(7, 29):
            following = None
            for b in range(10, 1, -1):
                following = frame(n, 16, b, following)
            for u in (16, 32, 64):
                frame(n, u, 1, following)
    print("Fine", counts[0], "pooled", counts[1], "fallback", counts["fallback"])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    exact = replay.R.generate(verify=True)
    _, frames, charges, _ = evaluate(exact)
    check(exact, frames, charges)
