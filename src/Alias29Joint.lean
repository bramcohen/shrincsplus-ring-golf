import Alias29Tree
import Alias29Moment
namespace Short2755.Primary.RootGame.Alias29
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 10000
structure Account (O S : Type) [Fintype O] (mass : ℚ) where
 count : S → ℕ
 child : S → Bool → S
 root : O → S
 load : ℕ
 initial : ∑ j, count (root j) ≤ load
 kept : O × (Fin 44 → Bool) → ℚ
 empty : ∀ j, share count child root load 44 j = 0 → kept j = 0
 subset : ∑ j, kept j ≤ mass
 reciprocal : O × (Fin 44 → Bool) → ℚ
 covers : ∀ j, 1 / share count child root load 44 j ≤ reciprocal j
variable {O S : Type} [Fintype O] {v : ℚ}
def Account.cost (a : Account O S v) :=
 v - ∑ j, a.kept j + ∑ j, (a.kept j)^2 * a.reciprocal j / (4*width)
theorem Account.dominates (a : Account O S v) : fee width v ≤ a.cost := by
 have hb : 0 < width := by decide +kernel
 apply (treeFee a.count a.child hb a.root a.load 44 a.initial a.kept a.kept v a.empty a.subset).trans
 unfold Account.cost
 apply add_le_add le_rfl
 apply sum_le_sum
 intro j _
 rw [sub_self, zero_add, div_eq_mul_one_div ((a.kept j)^2)]
 exact div_le_div_of_nonneg_right
  (mul_le_mul_of_nonneg_left (a.covers j) (sq_nonneg _)) (by positivity)
end
end Short2755.Primary.RootGame.Alias29
