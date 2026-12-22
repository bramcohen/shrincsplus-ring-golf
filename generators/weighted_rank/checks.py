"""Emit the date checks, with the fourth date split by its ten walks."""
from pathlib import Path
import sys

NAMESPACE = "Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted"


def render(bank):
    date = 4 * bank + 3
    cost = f"costs{bank}"
    walks = f"walks {bank} 1"
    walk = [f"({walks}).getD {i} {{}}" for i in range(10)]
    ordinary = "\n".join(
        f"theorem checkedDate{4 * bank + i} : fullTest {cost}_{i} {cost}_4 {4 * bank + i} = true := by decide +kernel"
        for i in range(3)
    )
    parts = "\n".join(
        f"private theorem part{i} : part {cost}_3 {cost}_4 {date} ({term}) = true := by decide +kernel"
        for i, term in enumerate(walk)
    )
    entries = ",\n      ".join(walk)
    lemmas = ",".join(f"part{i}" for i in range(len(walk)))
    return f"""import Uniform2754LateWeightedTests
import Uniform2754LateWeightedCosts{bank}

namespace {NAMESPACE}

namespace Rank

set_option maxRecDepth 30000
set_option maxHeartbeats 50000000

{ordinary}

{parts}

theorem checkedDate{date} : fullTest {cost}_3 {cost}_4 {date} = true := by
  change (({walks}).all (part {cost}_3 {cost}_4 {date})) = true
  have eq : {walks} = [{entries}] := by decide +kernel
  rw [eq]
  simp only [List.all_cons,List.all_nil,{lemmas},Bool.and_self]

#print axioms checkedDate{date}
end Rank
end {NAMESPACE}
"""


if __name__ == "__main__":
    for bank in (0, 1, 2, 8):
        Path(sys.argv[1], f"Uniform2754LateWeightedChecks{bank}.lean").write_text(render(bank))
