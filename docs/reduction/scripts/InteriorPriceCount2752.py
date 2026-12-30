"""Replay every band and count equal tariff and ten-argument price calls."""
from functools import cache
from pathlib import Path
from struct import Struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from InteriorInputCount2752 import rows, ticks


def main():
    fold = ticks.F
    tariffs = {}
    keys = set()
    pack = Struct('<11H').pack
    calls = 0

    @cache
    def tag(q, c):
        return tariffs.setdefault(fold.tariff(q, c), len(tariffs))

    def price(q, c, y):
        nonlocal calls
        calls += 1
        keys.add(pack(tag(q, c), *y))
        return fold.price(q, c, y)

    expected = 0
    for u, q, e, j, tr in rows():
        fold.P.rates(u, q, e, j, tr, cover_price=price)
        expected += 8 * (35-j)
    assert calls == expected == 1589312
    print('Price calls', calls, 'distinct arguments with tariff', len(keys))


if __name__ == '__main__':
    main()
