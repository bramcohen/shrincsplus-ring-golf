import Uniform2752InteriorBandEntryRow
import Uniform2752InteriorBandInitialMass

/-! The tail allowance covers a partition of the word probabilities.
Both sides use the same mask total. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Bands.Boundary

def splitSide {α : Type} [Fintype α] (side : α → Bool) (w : α → ℚ) : Pair :=
  ⟨∑ x, if side x then 0 else w x, ∑ x, if side x then w x else 0⟩

theorem split_total {α : Type} [Fintype α] (side : α → Bool) (w : α → ℚ) :
    (splitSide side w).left + (splitSide side w).right = ∑ x, w x := by
  simp only [splitSide, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases h : side x <;> simp

theorem tail_fits {α : Type} [Fintype α] {core : Pair} {a : Allowance}
    (side : α → Bool) (mass cost : α → ℚ)
    (nn : ∀ x, 0 ≤ mass x) (cn : ∀ x, 0 ≤ cost x)
    (law : ∑ x, mass x ≤ 1) (cap : ∀ x, cost x ≤ a.tail)
    (tail0 : 0 ≤ a.tail) (left : core.left ≤ a.left) (right : core.right ≤ a.right) :
    let p := splitSide side (fun x => mass x * cost x)
    Fits ⟨core.left+p.left,core.right+p.right⟩ a := by
  let w := fun x => mass x * cost x
  have nw : ∀ x, 0 ≤ w x := fun x => mul_nonneg (nn x) (cn x)
  have lc : 0 ≤ (splitSide side w).left :=
    sum_nonneg fun x _ => by split <;> first | exact le_rfl | exact nw x
  have rc : 0 ≤ (splitSide side w).right :=
    sum_nonneg fun x _ => by split <;> first | exact le_rfl | exact nw x
  have total : (splitSide side w).left + (splitSide side w).right ≤ a.tail := by
    rw [split_total]
    calc
      _ ≤ ∑ x, mass x * a.tail := sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (cap x) (nn x)
      _ ≤ a.tail := by rw [← sum_mul]; exact mul_le_of_le_one_left tail0 law
  change Fits ⟨core.left+(splitSide side w).left,core.right+(splitSide side w).right⟩ a
  constructor <;> dsimp only <;> linarith

theorem center_sum (q u c : ℕ) :
    ∑ _ ∈ powersetCard c (univ : Finset (Fin q)), ((u-1 : ℕ) : ℚ)^(q-c) =
      (binomial u q c : ℚ) := by
  simp [binomial,card_powersetCard]

#print axioms split_total
#print axioms tail_fits
#print axioms center_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
