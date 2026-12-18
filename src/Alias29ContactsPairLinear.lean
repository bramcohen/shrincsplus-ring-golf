import Alias29ContactsPairSweep
import Alias29ContactsPairFlipMean
import Alias29ContactsScale
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000

abbrev Local (H : Type) := Bool → Bool → (H → Status) → ℚ
variable {H : Type} [Fintype H] [DecidableEq H]
def stencil (b : ℕ) (x : Bits 4) : Bits 4 :=
  fun i => if 0<4*b+i.val then x i else false

theorem corrected (k : Fin 3) (z : Core k) (d : Bool) (b : Fin 11) :
    stencil b.val ((takeChanges (z.2,d)).1 b) = flipWord (routeOf k z) (4*b.val) := by
  funext i
  rw [stencil]
  split
  · rename_i h;exact (agrees k z d b i h).symm
  rename_i h
  simp [flipWord,show 4*b.val+i.val=0 by omega]

def linear (u b : ℕ) (x : Bits 4) (mark : Marks H) (F : Local H) : Local H :=
  advanceFee u b (stencil b x) mark (fun _ => F)

variable (u b : ℕ) (x : Bits 4) (mark : Marks H)
  (incoming seen : Bool) (g : H → Status)
theorem positive {F : Local H} (p : ∀ i j k, 0 ≤ F i j k) :
    0 ≤ linear u b x mark F incoming seen g := by
  unfold linear advanceFee jointSum quoteWord
  apply sum_nonneg
  intro d _
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro l _
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro z _
  exact mul_nonneg (prod_nonneg fun _ _ => costPos ..)
    (mul_nonneg (nonnegAvg _) (p _ _ _))

theorem increase {F G : Local H} (p : ∀ i j k, F i j k ≤ G i j k) :
    linear u b x mark F incoming seen g ≤ linear u b x mark G incoming seen g := by
  unfold linear advanceFee jointSum quoteWord
  apply sum_le_sum
  intro d _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro l _
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro z _
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (p _ _ _) (nonnegAvg _)) (prod_nonneg fun _ _ => costPos ..)

theorem avgDivide {A : Type} [Fintype A] (f : A → ℚ) (c : ℚ) :
    avg (fun a => f a / c) = avg f / c := by
  unfold avg
  rw [←sum_div]
  ring

def average {A : Type} [Fintype A] (F : A → Local H) : Local H :=
  fun i j k => avg (fun a => F a i j k)

theorem linearMean {A : Type} [Fintype A] (F : A → Local H) :
    avg (fun a => linear u b x mark (F a) incoming seen g) =
      linear u b x mark (average F) incoming seen g := by
  simp only [linear,advanceFee,jointSum,quoteWord,average,avgSeries,avgDivide,avgTimes]

#print axioms linearMean
#print axioms increase
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
