"""Check every per-call vector through its recorded maximum."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from InteriorStrictPairs2752 import T, F


def main():
    assert __debug__
    plan = T.load(HERE.parents[2] / "src" / "Uniform2752InteriorBandPlan.lean")
    cases = calls = ordinary = tail = 0
    peak = (0,)
    for (u, q, j, branch), digit in plan:
        for e in T.frozen.caps(q, digit):
            p = F.P.rates(u, q, e, j, bool(branch), cover_price=F.price)
            cases += 1
            assert len(p.slots) == 44
            for t, row in enumerate(p.slots):
                assert len(row) == 8
                for f, slot in enumerate(row):
                    if t == j:
                        assert slot.maximum == 65536
                        continue
                    calls += 1
                    ordinary += j < t <= 35
                    tail += t >= 36
                    assert 0 <= slot.maximum < 65536
                    peak = max(peak, (slot.maximum,u,q,j,int(branch),e,t,f))
    assert cases == 9704 and calls == cases * 43 * 8
    print(cases, calls, ordinary, tail, peak)


if __name__ == "__main__":
    main()
