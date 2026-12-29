"""Generate the sparse middle-book mass list and its slab checks."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeSixRank import projected

rows = sorted(projected(2).items())
assert len(rows) == 2338 and sum(r for _, r in rows) == 16*1445
print("""import RetainProjected2752

namespace RetainPacked2752.Projected
open RetainBatch2752
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
""")
chain = "[]"
for x in range(10):
    group = [(p, r) for p, r in rows if p[0] == x]
    print(f"def slice{x} : Batch Point := [")
    print(",\n".join(f"  (({i},{y},{z},{w}),{r})" for (i, y, z, w), r in group))
    print(f"""]

theorem slice{x}_eq : slab 7 {x} = slice{x} := by
  decide +kernel
""")
    chain += f" ++ slice{x}"
print(f"""def middle : Batch Point :=
  {chain}

theorem middle_eq : concat (slab 7) 10 = middle := by
  unfold middle
  simp only [concat, {', '.join(f'slice{x}_eq' for x in range(10))}]

end RetainPacked2752.Projected""")
