"""Cache slices used by the first three nonzero tariff calls."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeMenuRank import rank
from Uniform2754WorkerThreeMenuRows import front, rear
from RetainFirstProfile62752 import show

NS = "RetainPacked2752.ColdJoin.First"


def rows():
    first = front(6, 0, 0, 0, 15, False)
    yield "front15", "Front", [((0, 15, 0, 6, "false", a, h), first[a, 0, h])
                               for a in range(7) for h in range(a+1)]
    words = set()
    for p in range(2):
        weights = rank(0, p, 0)
        words.update(v for v, _ in weights)
        for j in range(p+1):
            yield f"rank{p}{j}", "Rank", [((0, p, 0, j, v), weights[v, j]) for v in range(16)]
    assert not words.intersection({4, 8})
    for v in sorted(words):
        last = rear(6, v, 0, 2)
        yield f"rear{v}", "Rear", [((0, 0, v, "false", 0, e, i), last[e, 0, i])
                                  for e in range(7) for i in range(e+1)]


def emit():
    print(f"""import RetainPriceCache2752
import RetainListedRear2752

namespace {NS}
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal (tables readRear_eq)
set_option maxHeartbeats 50000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 65536
""")
    groups = {"Rear": [], "Rank": []}
    for name, kind, data in rows():
        show(name, f"PriceCache.{kind}", data)
        step = "  rw [readRear_eq]\n" if kind == "Rear" else ""
        print(f"""theorem {name}_eq :
    PriceCache.Valid (PriceCache.read{kind} (tables 6)) {name} := by
{step}  unfold PriceCache.Valid
  decide +kernel
""")
        if kind in groups:
            groups[kind].append(name)
    for kind, names in groups.items():
        chain = names[0] + "_eq"
        for name in names[1:]:
            chain = f"({chain}.append {name}_eq)"
        print(f"""def first{kind} := {' ++ '.join(names)}

theorem first{kind}_eq :
    PriceCache.Valid (PriceCache.read{kind} (tables 6)) first{kind} :=
  {chain}
""")
    print(f"end {NS}")


if __name__ == "__main__":
    emit()
