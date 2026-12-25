"""Exact secondary limits and seven- and ten-load pool arithmetic for Dependencies.

Run with Python 3.11+. The four input prices are assumptions.
"""
from fractions import Fraction as F
from itertools import product


def decimal(x, digits=6):
    units = 10**digits
    q, remainder = divmod(x * units, 1)
    assert not remainder
    return f"{q//units}.{q%units:0{digits}d}"


def freshness():
    # Test the implication for one final value at a time. The other
    # encodings do not enter either log or its membership test.
    replies = (None, 0, 1, 2)
    entries = list(product(range(2), replies))
    checked = 0
    for images in product((None, 0, 1), repeat=3):
        decode = dict(zip(replies, (None, *images)))
        for length in range(4):
            for log in product(entries, repeat=length):
                machine = [(m, decode[v]) for m, v in log]
                assert len(machine) == len(log)
                for m, signature, encoded in product(range(2), range(2), range(3)):
                    if decode[encoded] == signature:
                        if (m, signature) not in machine:
                            assert (m, encoded) not in log
                        checked += 1
    assert checked == 27 * 4 * (1 + 8 + 8**2 + 8**3)
    print("freshness checks", checked)


def main():
    if not __debug__:
        raise SystemExit("run without -O")
    freshness()
    # Released status, true flag and two empty tickets, at the cited revision.
    a, i, radius, mark = 6, 1, 1, False
    born = 4 * a + i + 1
    old = 1 if born + 11 <= 36 else 8
    warm_units = (
        1 if born + 11 <= 36 else 4 if a <= 7 and not (radius == 4 and mark) else 8
    )
    assert born + 9 <= 36
    assert F(old, 2048) == F(1, 256) > F(warm_units, 2048) == F(1, 512)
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
    available = F(538527079, 10**5) + F(1406857192, 10**5)
    pool = (available - direct) / scale
    seven_pool = (available - F(1314555862, 10**5)) / scale
    assert seven_pool == F(43527160221, 7550000)
    assert pool == F(45798068487, 7550000)
    assert deep <= 2731
    print("Maximum low from flexible", max_low)
    print("Ten-load pool", pool)
    print("Seven-load pool", seven_pool)
    # Posted price excludes the truncation fee. Charge it once in the low bound.
    posted = F("958.914184783") + F("103.713903664")
    retained = posted + F("0.123")
    updated_low = retained + three + other
    updated_high = F("569.156")
    joint = updated_low + updated_high
    assert F(596802798, 2**20) < updated_high <= 2731
    assert posted == F("1062.628088447") and retained == F("1062.751088447")
    assert other == F("2037.878258")
    assert 4980 - updated_low == F("9.140004553")
    assert F("5765.18678") - joint == F("225.170784553")
    assert joint <= F("5765.18678") <= seven_pool < pool
    print("Conditional low and joint", decimal(updated_low, 9), decimal(joint, 9))
    for warm in (F("951.624"), F("958.920")):
        low = warm + terminal + three + other + F("0.123")
        total = low + deep
        room = pool - total
        deficit = total - seven_pool
        assert low <= 5000 and room > 0
        if warm == F("958.920"):
            assert deficit == F(35111430343, 151000000)
            assert low == F("4984.730813") and low > 4980
            assert total == F("5997.712813")
            assert room == F(10306734977, 151000000)
            assert room > F("68.256523")
            assert F("6237.8397285") - total == F("240.1269155")
        else:
            assert deficit == F(34009734343, 151000000)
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
            "ten-load spare",
            room,
            "seven-load deficit",
            deficit,
        )


if __name__ == "__main__":
    main()
