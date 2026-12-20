import Uniform2754HighSourceOrderedEventOrdWordNormal
import Uniform2754HighSourceOrderedEventOrdWordSolo
import Uniform2754HighSourceOrderedEventOrdPinSharedBudget

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open Finset RunChain ForestMass PinFlow PinFlow.Route
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable (large wide z : Bool) (w : ℕ → Bool) (path : ℕ → Site)
  (hp : ∀ t, path (t+1) = step (path t) (w t))
local notation "P" => parameters large wide z
local notation "R" => fullRoots path w
local notation "Q" => ((Forest.FPar.q P) : ℚ)
local notation "r" => rowR (Forest.FPar.u P) (Forest.FPar.z P)
local notation "F" => Frow (ForestMass.weight P)
local notation "A" => rowA P
local notation "B" => rowB P
local notation "S" => table Q r F R A B 46
local notation "e" => bearing Q r F R B S
local notation "chainD" => ForestMoment.extend (schedule large wide z w path)
local notation "feeB" => (fun t => 1+(B t:ℝ))

def sharedCost (N : ℕ) :=
  ∑ U ∈ clusters (middle R N 36), shared R e N U * Route.forced R B (rawSolo R e) N 36 U

include hp in
theorem late_le_shared {N : ℕ} (hN : N ≤ 46) (cap : Family N → ℝ)
    (solo_le : ∀ Y ∈ middle R N 36, Route.price B (rawSolo R e) Y ∅ ≤ cap Y)
    {K L T : ℝ} (total : ∑ Y ∈ middle R N 36, cap Y ≤ K)
    (residual : sharedCost large wide z w path N ≤ L)
    (tail : ∑ Y ∈ RunChain.tail R N 46, jointCharge large wide z w path Y ≤ T)
    (fit : K + L + T ≤ 5/21) :
    woLate2 Q r F R A B N ≤ 1/4 := by
  have hA : ∀ t, 0 ≤ A t := fun _ => le_max_right _ _
  have hB : ∀ t, 0 ≤ B t := fun _ => le_max_right _ _
  have he : ∀ t x, 0 ≤ e t x := bearing_nonneg (rateOK large wide z) hB (table_nonneg (rateOK large wide z) hA hB 46)
  have hR (t : ℕ) : R t = ∅ ∨ ∃ y, R t = {y} := by
    unfold fullRoots
    split
    · exact Or.inr ⟨_,rfl⟩
    · exact Or.inl rfl
  have hx : ∑ Y ∈ middle R N 36, excess (jointCharge large wide z w path) cap Y ≤ L :=
    (shared_bound he hB hR Subset.rfl solo_le).trans residual
  apply late_le large wide z w path hp hN
  rw [← sum_filter_add_sum_filter_not _ (TailEmpty 46) (jointCharge large wide z w path)]
  refine le_trans (add_le_add (le_trans ?_ (add_le_add total hx)) tail) fit
  rw [← sum_add_distrib]
  refine sum_le_sum fun Y _ => ?_
  exact sub_le_iff_le_add'.mp (le_max_left _ _)


theorem charge_terminal {N : ℕ} {Y : Family N} (hy : ¬ TailEmpty N Y) :
    jointCharge large wide z w path Y = 0 := by
  unfold TailEmpty at hy
  push Not at hy
  obtain ⟨i,hi,hy⟩ := hy
  obtain ⟨x,hx⟩ := hy
  have hp : (0+i.val,x) ∈ pinsOf 0 Y := mem_pinsOf.mpr ⟨i,x,hx,rfl⟩
  exact ForestJoint.joint_terminal hp (by simpa using hi)

include hp in
theorem late_of_shared (orient : w 9 = true) {N : ℕ} (hn : N ≤ 46)
    (hcost : sharedCost large wide z w path N ≤ 1987/10000) :
    woLate2 Q r F R A B N ≤ 1/4 := by
  have hc := middle_mass large wide z w path hp orient R N
  have hz : ∑ Y ∈ RunChain.tail R N 46, jointCharge large wide z w path Y = 0 := by
    apply sum_eq_zero
    intro Y hy
    apply charge_terminal
    exact fun he => (mem_filter.mp hy).2 (fun i hi => he i (by omega))
  refine late_le_shared large wide z w path hp hn (fun Y => (chainD).mass (readDay Y) 36 9 ∅)
    ?_ hc hcost hz.le (by norm_num)
  intro Y hy
  simpa only [PinFlow.Route.price,sdiff_empty] using empty_bundle_le large wide z w path hp hy

#print axioms late_of_shared
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
