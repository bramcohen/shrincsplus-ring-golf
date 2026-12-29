"""Materialize the two sample tariff calls in independently testable tables."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeMenuRank import rank
from Uniform2754WorkerThreeMenuRows import front, rear


def sample(name):
    if name == "Rank":
        row = rank(0, 0, 0)
        assert row == {(15, 0): 2**500}
        return [((0, 0, 0, 0, v), row[v, 0]) for v in range(16)]
    r = int(name.endswith("1"))
    degree = 4-r
    if name.startswith("Front"):
        row = front(6, 0, 2*r, r, 1, False)
        return [((0, 1, r, 6-2*r, "false", a, h), row[a, 0, h])
                for a in range(degree+1) for h in range(a+1)]
    row = rear(6, 15, 0, 4 if r else 2)
    return [((r, 0, 15, "false", a, e, j), row[e, a, j])
            for a in range(2*r+1) for e in range(a, a+degree+1) for j in range(e+1)]


def data(name):
    kind = name.rstrip("01")
    rows = sample(name)
    print(f"def sample{name} : List (RetainPacked2752.PriceCache.{kind} × Nat) := [")
    for i, (key, val) in enumerate(rows):
        key_text = ",".join(map(str, key))
        suffix = "," if i+1<len(rows) else ""
        print(f"  (({key_text}),{val}){suffix}")
    print("]\n")


def emit(name):
    kind = name.rstrip("01")
    assert name in ["Front0", "Rear0", "Front1", "Rear1", "Rank"]
    print("""import RetainPriceCache2752
import RetainTableInputs2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal
open RetainPacked2752.PriceCache
set_option maxHeartbeats 50000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 65536
""")
    data(name)
    print(f"""theorem sample{name}_eq : RetainPacked2752.PriceCache.Valid (RetainPacked2752.PriceCache.read{kind} (tables 6)) sample{name} := by
  unfold RetainPacked2752.PriceCache.Valid
  decide +kernel

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal""")


if __name__ == "__main__":
    emit(sys.argv[1])
