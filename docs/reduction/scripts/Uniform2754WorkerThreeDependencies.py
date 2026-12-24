"""Exact secondary limits and ten-load pool arithmetic for Dependencies.

Run with Python 3.11+. The four input prices are assumptions.
"""
from fractions import Fraction as F


def decimal(x, digits=6):
    units = 10**digits
    q, remainder = divmod(x * units, 1)
    assert not remainder
    return f"{q//units}.{q%units:0{digits}d}"


def main():
    if not __debug__:
        raise SystemExit("run without -O")
    scale = F(151, 138)
    # Ledger.flexible, with ClosedHigh.screenedPrices substituted.
    low_limit = F(332225862, 10**5)
    high_limit = F(1876999989999, 10**9)
    max_low = (low_limit - 277 + 3089) / scale
    assert max_low == F(21163192239, 3775000)
    assert 5606 < max_low < 5607
    assert low_limit - (277 + scale * 5000 - 3089) == F(2288192239, 3450000)
    assert scale * 2731 - 1136 + 23 <= high_limit

    deep = F("1012.982")
    terminal = F("117.578906")
    three = F("1870.230649")
    other = F("376.549258") + F("508.13") + F(1199570944, 2**20) + F("9.199")
    direct = F(1281644148, 10**5)
    pool = (F(538527079, 10**5) + F(1406857192, 10**5) - direct) / scale
    assert pool == F(45798068487, 7550000)
    assert deep <= 2731
    print("Maximum low from flexible", max_low)
    print("Combined pool", pool)
    for warm in (F("951.624"), F("958.920")):
        low = warm + terminal + three + other + F("0.123")
        total = low + deep
        room = pool - total
        assert low <= 5000 and room > 0
        if warm == F("958.920"):
            assert low == F("4984.730813") and low > 4980
            assert total == F("5997.712813")
            assert room == F(10306734977, 151000000)
            assert room > F("68.256523")
            assert F("6237.8397285") - total == F("240.1269155")
        else:
            assert low == F("4977.434813") and low <= 4980
            assert total == F("5990.416813")
            assert room == F(11408430977, 151000000)
        print(
            "warm",
            decimal(warm, 3),
            "low",
            decimal(low),
            "total",
            decimal(total),
            "spare",
            room,
        )


if __name__ == "__main__":
    main()
