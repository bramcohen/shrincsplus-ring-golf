"""Check conditional H-pad and unrestricted Sweep interval prices."""
from fractions import Fraction as Q
from math import ceil, floor
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).parent))
from size_balance_blocks_2752 import TICKS, read


def arrays(name):
    return [list(map(int, row.split(",")))
            for row in re.findall(r"\[([0-9,\s]+)\]", read(name)) if "," in row]


def main():
    bank = arrays("Alias29Pooled")[:3]
    early = arrays("Uniform2752LargeOriginalCaps")
    dates = arrays("Uniform2752LargeDateCaps")
    sweep = arrays("Uniform2752LargePortTotals")[:3]
    assert len(early) == 6 and len(dates) == 24
    assert all(len(row) == 17 for row in early + dates)
    assert list(map(len, sweep)) == [23, 27, 28]
    spill = 21242
    totals = [sum(map(sum, a)) for a in (early[:3], early[3:], dates, sweep)]
    print("totals", totals)
    assert totals == [390492639, 9286386, 114961936, 5284316]
    base = sum(totals) - 1518252 - 29459 + spill
    cap = floor(TICKS * (Q(71358, 100) - Q(109*4002, 4379)))
    print("limit", cap, "legacy room", cap-sum(totals), "direct room", cap-base)

    def screen(drop, keep, final, excluded=4):
        def price(k, q):
            if q >= 46:
                return sweep[k][q-46]
            assert q > 29  # the revised row at 29 is never copied or omitted
            return (early[k][q-29] + early[k+3][q-29] +
                    (sum(row[q-29] for row in dates[k::3]) if final else 0))

        ends = [q for q in range(29, 46) if q not in drop] + keep
        assert {29, 68, 72, 73} <= set(ends)
        premium = no_spill = rows = 0
        largest = Q(0)
        for left, r in zip(ends, ends[1:]):
            extra = copies = Q(0)
            for k, u in enumerate((16, 32, 64)):
                if r >= 46 + len(sweep[k]):
                    continue
                rows += int(r >= 46)
                coeff = Q(0)
                for q in range(left+1, r):
                    ratio = Q(bank[k][q], bank[k][r])
                    if r < 46:
                        ratio *= Q(u, u-excluded)**(r-q)
                        coeff += ratio
                    else:
                        assert final or q >= 46
                    extra += ratio * price(k, r) - price(k, q)
                largest = max(largest, coeff)
                copies += coeff
            premium += ceil(extra + spill * copies)
            no_spill += ceil(extra)
        pooled = no_spill + ceil(spill * largest)
        print("excluded", excluded, "kept", rows, "triples", rows*8,
              "extra", premium, "pooled", pooled, "margin", cap-base-pooled)

    original = {33, 35, 37, 39, 41, 43, 44}
    screen(original, [46, 48, 51, 55, 59, 63, 68, 72, 73], False)
    screen({34, 36, 38, 40, 42, 43, 45}, [46, 49, 53, 58, 63, 68, 72, 73], True)
    screen(original, [47, 49, 53, 58, 63, 68, 72, 73], False)
    screen(original, [47, 51, 56, 62, 68, 72, 73], False, 3)
    names = ["Uniform2752Sweep" + family + str(u) for family in ("Directed", "DonorCert")
             for u in (16, 32, 64)] + ["Uniform2752SweepWaveBooks"]
    print("raw", sum(len(read(name).encode()) for name in names))


if __name__ == "__main__":
    main()
