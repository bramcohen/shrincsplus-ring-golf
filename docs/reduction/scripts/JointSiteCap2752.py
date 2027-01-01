"""Enumerate the arrival sites used by the selected interior plan."""
from pathlib import Path

from Uniform2752InteriorBandTicks import F, frozen, load


def main():
    plan = load(Path(__file__).resolve().parents[3] / "src/Uniform2752InteriorBandPlan.lean")
    best = (0,)
    count = 0
    for (u, q, j, branch), digit in plan:
        for e in frozen.caps(q, digit):
            prices = F.P.rates(u, q, e, j, bool(branch), cover_price=F.price)
            assert len(prices.arrivals) == 4
            for row, sites in enumerate(prices.arrivals):
                assert len(sites) == 44
                for s, price in enumerate(sites):
                    assert (price > 0) == (1024 < u * 2**s)
                    best = max(best, (price, u, q, j, int(branch), e, 2 * row + 1, s))
                    count += 1
    print("sites", count, "maximum", *best)


if __name__ == "__main__":
    main()
