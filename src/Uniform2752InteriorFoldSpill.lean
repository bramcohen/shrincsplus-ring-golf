import Uniform2752InteriorFoldRows

/-! Statement and proofs; built by the lead before landing.

InteriorFold plan §6 (docs/reduction/Uniform2754WorkerThreeInteriorFoldPlan.md), the spill ceilings
`spillTicks(k,q) = ⌈W(k,q) · spillS u q⌉` at `u = 16·2^k`, `4 ≤ q ≤ 28`, from
docs/reduction/scripts/Uniform2754WorkerThreeInteriorParts.py. `spill_ceil` is the hypothesis `hsp` of
`joint_of_rows` at `sp = spillTicks` (checked by `decide +kernel`, as `spill_rows`); `spill_ceil_sum`:
their sum is `3,752,528` (the table's spill column: 1,605,252 + 2,075,920 + 71,356). No hypotheses. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace InteriorFold

/-- The spill ceilings, rows `k = 0, 1, 2`, columns `q = 4, …, 28`. -/
def spillTab : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 77, 768, 3838, 12784, 31944, 63865, 106410, 151983, 189956, 211053, 211062, 191898, 159947, 123072, 87941, 58654],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 39, 419, 2304, 8448, 23235, 51129, 93766, 147406, 202781, 247985, 272960, 273160, 250599, 212235, 166918, 122536],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 14, 73, 271, 751, 1668, 3089, 4902, 6810, 8409, 9346, 9444, 8749, 7482, 5942, 4404]]

/-- The spill ticks of a pair. -/
def spillTicks (k : Fin 3) (q : ℕ) : ℕ := ((spillTab.getD k.val []).getD (q - 4) 0)

theorem spill_ceil_all : ∀ k : Fin 3, ∀ i : Fin 28, 4 ≤ i.val + 1 →
    2^20 * 10^6 * weightW k (i.val+1) * spillS (16 * 2^k.val) (i.val+1) ≤
      (spillTicks k (i.val+1) : ℚ) := by
  unfold weightW
  decide +kernel

/-- `hsp` of `joint_of_rows` at the spill ceilings. -/
theorem spill_ceil (k : Fin 3) (i : Fin 28) (hq : 4 ≤ i.val + 1) :
    W k (i.val+1) * spillS (16 * 2^k.val) (i.val+1) ≤ (spillTicks k (i.val+1) : ℚ) :=
  spill_ceil_all k i hq

theorem spill_ceil_sum : ∑ k : Fin 3, ∑ i : Fin 28,
    (if 4 ≤ i.val + 1 then spillTicks k (i.val+1) else 0) = 3752528 := by
  decide +kernel

#print axioms spill_ceil_all
#print axioms spill_ceil
#print axioms spill_ceil_sum

end InteriorFold
end
end Short2755.Primary.RootGame.Alias29.Reentry
