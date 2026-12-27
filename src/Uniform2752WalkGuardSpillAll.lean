import Uniform2752WalkGuardSpillTotal

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §4.2 of the note Uniform2754WorkerThreeWalkGuard: `spill_total` without the assumption
that the column weights vanish above column 9. A column `l > 9` spills through every degree, so its
projection bound is the whole of inequality (2), `2^500` (`proj_col`); a column `l ≤ 9` spills only
the high part (`spill_col`). With `highSum' V q l` equal to `highSum` for `l ≤ 9` and `2^500`
above, `spill_all`: `∑_{j ≤ q} spill q V w j ≤ ∑_{l ≤ q} w l · highSum' V q l`. -/
namespace WarmCore.Intake.Light
open Finset Token

/-- The spill share of inequality (2): the high part for `l ≤ 9`, all of it above. -/
def highSum' (V : WarmCore.Cube) (q l : Nat) : Nat := if l ≤ 9 then highSum V q l else 2 ^ 500

theorem spill_big (q l W : Nat) (hl : 9 < l) (hl' : l ≤ q) (hq : q ≤ 28) (V : WarmCore.Cube)
    (hcube : CubeAt V l) :
    ∑ j ∈ range (q + 1), (∑ h ∈ range (min (q - l) 2 + 1), ∑ y ∈ range (q - l - min (q - l) 2 + 1),
      (if h + y < 26 ∧ j ≤ l + (h + y) then
        W * share (q - l) h y * (if 9 < l + (h + y) then top V l (h + y) j else 0) else 0)) ≤
      W * 2 ^ 500 := by
  refine Nat.le_trans (Nat.le_of_eq ?_) (proj_col q l W hl' hq V hcube)
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro y _
  have h9 : 9 < l + (h + y) := by omega
  simp only [h9, if_true]

theorem spill_all (q : Nat) (V : WarmCore.Cube) (w : Nat → Nat) (hq : q ≤ 28)
    (hcube : ∀ l, l ≤ 28 → CubeAt V l) :
    ∑ j ∈ range (q + 1), spill q V w j ≤ ∑ l ∈ range (q + 1), w l * highSum' V q l := by
  by_cases hq9 : 9 < q
  · unfold spill
    simp only [show ¬ q ≤ 9 by omega, if_false, addN_eq]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro l hl
    have hl' := Finset.mem_range.mp hl
    by_cases h9 : l ≤ 9
    · simp only [highSum', h9, if_true]
      exact spill_col q l (w l) h9 hq9 hq V (by omega)
    · simp only [highSum', h9, if_false]
      exact spill_big q l (w l) (by omega) (by omega) hq V (hcube l (by omega))
  · unfold spill
    simp only [show q ≤ 9 by omega, if_true]
    simp

#print axioms spill_big
#print axioms spill_all
end WarmCore.Intake.Light
