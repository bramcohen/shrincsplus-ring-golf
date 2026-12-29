"""Render the two original large-load price columns from DeepFull --full."""
from pathlib import Path
import re
import sys


def render(transcript):
    rows = re.findall(r"^through (\d+) (\d+) (\d+) (\d+)$", transcript, re.M)
    rows = [tuple(map(int, row)) for row in rows]
    expected = [(u, q) for u in (16, 32, 64) for q in range(29, 46)]
    if [(u, q) for u, q, _, _ in rows] != expected:
        raise ValueError("expected the 51 cumulative DeepFull rows in width and load order")
    if rows[-1][2:] != (390492639, 9286386) or "rest and hm 388974387 9278169" not in transcript:
        raise ValueError("missing or unexpected DeepFull totals")
    output = ["""import Uniform2752LargePortExit
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Original prices before the exit change

From the repository root, run
`python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeDeepFull.py --full | python3 -IB generators/large_original_caps.py`.
The columns are successive differences of the cumulative prices, ordered
by width and then by load from 29 to 45. The two totals below are proved
independently of the physical and directed endpoint comparisons.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Finset
open scoped Classical
noncomputable section
"""]
    for col, name in enumerate(("firstOriginal", "middleOriginal"), start=2):
        cumulative = [0] + [row[col] for row in rows]
        ticks = [b - a for a, b in zip(cumulative, cumulative[1:])]
        if min(ticks) < 0:
            raise ValueError("negative price")
        output.append(f"def {name} (k : Fin 3) (q : ℕ) : ℕ :=")
        output.append("  let prices : List ℕ :=")
        for k, prefix in enumerate(("if k = 0 then", "else if k = 1 then", "else")):
            output.append(f"    {prefix} {ticks[17*k:17*(k+1)]}")
        output.append("  if q < 29 then 0 else prices.getD (q-29) 0\n")
    output.append("""private theorem original_le (t : Fin 3 → ℕ → ℕ) :
    below (fun k q => (t k q : ℚ)) ≤ (↑(∑ k : Fin 3, ∑ i ∈ range 98, t k (i+1)) : ℚ) := by
  unfold below
  rw [Nat.cast_sum]
  refine sum_le_sum fun k _ => ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs
  · exact le_rfl
  · positivity

theorem firstOriginal_sum : below (fun k q => (firstOriginal k q : ℚ)) ≤ 390492639 := by
  have h : ∑ k : Fin 3, ∑ i ∈ range 98, firstOriginal k (i+1) = 390492639 := by decide +kernel
  simpa only [h, Nat.cast_ofNat] using original_le firstOriginal

theorem middleOriginal_sum : below (fun k q => (middleOriginal k q : ℚ)) ≤ 9286386 := by
  have h : ∑ k : Fin 3, ∑ i ∈ range 98, middleOriginal k (i+1) = 9286386 := by decide +kernel
  simpa only [h, Nat.cast_ofNat] using original_le middleOriginal

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
""")
    return "\n".join(output)


if __name__ == "__main__":
    dest = Path(__file__).resolve().parents[1] / "src/Uniform2752LargeOriginalCaps.lean"
    dest.write_text(render(sys.stdin.read()))
