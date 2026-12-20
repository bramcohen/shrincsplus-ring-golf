import Uniform2754HighSourceOrderedEventOrdPinShared
import Uniform2754HighSourceOrderedEventOrdPinAllowance

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open Finset ForestMass RunChain PinFlow PinFlow.Route
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable (h : Bool) (path : ℕ → Site)
  (hp : ∀ t, path (t+1) = step (path t) ((rows h).bits t))
local notation "b" => Rows.bits (rows h)
local notation "R" => fullRoots path b
local notation "Q" => (param.q : ℚ)
local notation "r" => rowR param.u param.z
local notation "F" => Frow (ForestMass.weight param)
local notation "A" => rowA param
local notation "B" => rowB param
local notation "S" => table Q r F R A B 46
local notation "e" => bearing Q r F R B S

def sharedCost (N : ℕ) :=
  ∑ U ∈ clusters (middle R N 36), shared R e N U * Route.forced R B (rawSolo R e) N 36 U

include hp in
theorem late_le_shared {N : ℕ} (hN : N ≤ 46) (cap : Family N → ℝ)
    (solo_le : ∀ Y ∈ middle R N 36, Route.price B (rawSolo R e) Y ∅ ≤ cap Y)
    {K L T : ℝ} (total : ∑ Y ∈ middle R N 36, cap Y ≤ K)
    (residual : sharedCost h path N ≤ L)
    (tail : ∑ Y ∈ RunChain.tail R N 46, jointCharge h path Y ≤ T)
    (fit : K + L + T ≤ 5/21) :
    woLate2 Q r F R A B N ≤ 1/4 := by
  have hA : ∀ t, 0 ≤ A t := fun _ => le_max_right _ _
  have hB : ∀ t, 0 ≤ B t := fun _ => le_max_right _ _
  have he : ∀ t x, 0 ≤ e t x := bearing_nonneg rateOK hB (table_nonneg rateOK hA hB 46)
  have hR (t : ℕ) : R t = ∅ ∨ ∃ y, R t = {y} := by
    unfold fullRoots
    split
    · exact Or.inr ⟨_,rfl⟩
    · exact Or.inl rfl
  have hx : ∑ Y ∈ middle R N 36, excess (jointCharge h path) cap Y ≤ L :=
    (shared_bound he hB hR Subset.rfl solo_le).trans residual
  apply late_le h path hp hN
  rw [← sum_filter_add_sum_filter_not _ (TailEmpty 46) (jointCharge h path)]
  refine le_trans (add_le_add (le_trans ?_ (add_le_add total hx)) tail) fit
  rw [← sum_add_distrib]
  refine sum_le_sum fun Y _ => ?_
  exact sub_le_iff_le_add'.mp (le_max_left _ _)

#print axioms late_le_shared
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
