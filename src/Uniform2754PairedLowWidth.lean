import Uniform2754PairedLowRows
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.LowRow
open Contacts Paths Finset
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}

theorem startBelow (hu : Width u) (hb : b<11) (hl : 2≤b) :
    startRate u b ≤ startRate 16 b := by
  rcases hu with rfl|rfl|rfl <;> interval_cases b <;> decide +kernel

theorem lessPrice (hu : Width u) (hb : b<11) (hl : 2≤b) (g : Status) (m : Bool) (r : Choice) :
    cost g u b m r ≤ cost g 16 b m r := by
  unfold cost
  split
  · exact le_rfl
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  cases g
  · exact le_rfl
  · exact startBelow hu hb hl
  · exact le_rfl

theorem linearBelow (hu : Width u) (hb : b<11) (hl : 2≤b) (x : Bits 4)
    (mark : Marks H) (i j : Bool) (g : H → Status)
    (F : Local H) (p : ∀ i j k, 0 ≤ F i j k) :
    linear u b x mark F i j g ≤ linear 16 b x mark F i j g := by
  obtain ⟨n,rfl⟩ : ∃ n, b=n+2 := ⟨b-2,by omega⟩
  unfold linear advanceFee jointSum quoteWord
  apply sum_le_sum
  intro d _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro l _
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (nonnegAvg _) (p ..))
  exact prod_le_prod (fun _ _ => costPos ..) (fun _ _ => lessPrice hu hb hl _ _ _)

theorem posExpected (u n : ℕ) (i j : Bool) (g : H → Status) :
    0 ≤ expected u defer finalFee n i j g := by
  unfold expected average avg
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro x _
  induction n generalizing i j g with
  | zero => exact (finiteGuard u _ safeDefer).pos _ _ _ _
  | succ n ih => exact positive _ _ _ _ i j g ih

def bandWidth (u b : ℕ) := if b < 2 then u else 16
theorem bandOK (hu : Width u) (b : ℕ) : Width (bandWidth u b) := by
  unfold bandWidth
  split
  · exact hu
  exact Or.inl rfl

theorem widen (hu : Width u) (hb : b<11) (x : Bits 4)
    (n : ℕ) (i j : Bool) (g : H → Status) :
    linear u b x defer (expected u defer finalFee n) i j g ≤
    linear (bandWidth u b) b x defer (expected u defer finalFee n) i j g := by
  unfold bandWidth
  split
  · exact le_rfl
  exact linearBelow hu hb (by omega) _ _ _ _ _ _ (posExpected _ _)
#print axioms widen
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.LowRow
