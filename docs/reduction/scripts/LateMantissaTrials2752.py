"""Check the aggregate late rate charge for alternative mantissa lengths."""
from fractions import Fraction
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from late_direct_round_rates import replay, rounded, solve
from late_direct_rate_layout import compact


def trial(deck, bits, caps, units):
    data = rounded(deck,bits+1)
    n = sum(len(row) for d in data.values() for t in (d.fine,d.pool) for row in t.values())
    assert n == 324155
    worst = Fraction()
    total = fails = 0
    for q in replay.LOADS:
        it = solve(q,data,[0]*11)
        for _ in range(3):
            checkpoint,u,x = next(it)
            assert not checkpoint
            fails += int(x > caps[u,q])
            worst = max(worst,Fraction(x,caps[u,q]))
            charge = ceil(units[u,q]*x)
            total += charge
            print(bits,q,u,charge,flush=True)
    late = total+16_334_585+89_609_654+384_789_314
    print("total",bits,late,fails,ceil(worst*10**6),ceil(n*(bits+10)/4),flush=True)


if __name__ == "__main__":
    _,caps,units = replay.costs()
    deck = compact(replay.R.generate(verify=True))
    for length in map(int,sys.argv[1:]):
        trial(deck,length,caps,units)
