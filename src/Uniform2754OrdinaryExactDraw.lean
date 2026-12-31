import Uniform2754OrdinaryGuarded
import Uniform2754OrdinaryShiftClub
import Uniform2754OrdinaryHistoryPlan
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 13500
variable {H : Type} [Fintype H] [DecidableEq H]
section
variable {S : Finset H} {f : H → ℕ} {k : ℕ}
def actualDraw (S : Finset H) (f : H → ℕ) (k : ℕ) (F : Finset H → ℕ → ℚ) :=
 ∑ i ∈ S,((min (f i) k:ℕ):ℚ) / k * F (S.erase i) (k-f i)
theorem actualPaid (paid : k ≤ ∑ i ∈ S,f i) (pos : 0<k)
  {F : Finset H → ℕ → ℚ} (next : ∀ V ⊆ S,∀ r,r ≤ ∑ i ∈ V,f i → 1 ≤ F V r) :
  1 ≤ actualDraw S f k F := by
 have l : (1:ℚ) ≤ (∑ i ∈ S,(min (f i) k : ℕ) : ℕ) / (k:ℚ) := by
  rw [le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast clipSum f k paid
 rw [Nat.cast_sum,sum_div] at l
 refine l.trans (sum_le_sum fun i hi => ?_)
 refine le_mul_of_one_le_right (by positivity) (next _ (erase_subset ..) _ ?_)
 have := sum_erase_add _ f hi
 omega
end
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Second
open Contacts Finset Partial Partial.Flex Partial.Flex.Wide.History2754
open Partial.Flex.Full2754.Positive
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {H : Type} [Fintype H] [DecidableEq H] {a : H → Path} {w : Path}
 {q z : ℕ} {d : Fin 4}
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Second
