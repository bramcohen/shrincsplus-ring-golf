import Uniform2754HighSourceOrderedEventOrdRootBudget

/-! The date-zero root set is empty and the normalizer uses the original
per-date power bound. This leaves 0.25539 for the shared part of the sum. -/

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


/-- Uniform shared condition with the uncharged date-zero factor. -/
def RootSharedTarget : Prop :=
  ∀ (large wide z : Bool) (v : ℕ → Bool), v 9 = true →
    sharedCost large wide z v (Reflect.path v) 46 ≤ 25539/100000

include hp in
theorem late_pow {N : ℕ} (hN : N ≤ 46)
    (hfit : (∑ Y ∈ RunChain.late R N, jointCharge large wide z w path Y) ≤ 292563/1000000) :
    woLate2 Q r F R A B N ≤ 13/10 - 1601/1600 := by
  apply (Rat.cast_le (K:=ℝ)).mp
  have ha : ∀ t, 0 ≤ A t := fun _ => le_max_right _ _
  have hb : ∀ t, 0 ≤ B t := fun _ => le_max_right _ _
  calc
    _ ≤ (2001/2000)^46 * ∑ Y ∈ RunChain.late R N, jointCharge large wide z w path Y := by
      unfold woLate2
      rw [Rat.cast_sum,mul_sum]
      exact sum_le_sum fun Y _ => (pays_joint_of_normal large wide z w path hN Y
        (normal_le_pow large wide z w path hp hN)).bound (rateOK large wide z) ha hb
    _ ≤ (2001/2000)^46 * (292563/1000000 : ℝ) :=
      mul_le_mul_of_nonneg_left hfit (by positivity)
    _ ≤ _ := by norm_num

include hp in
private theorem late_part {N : ℕ} (hN : N ≤ 46) (cap : Family N → ℝ)
    (solo_le : ∀ Y ∈ middle R N 36, Route.price B (rawSolo R e) Y ∅ ≤ cap Y)
    {K L T : ℝ} (total : ∑ Y ∈ middle R N 36, cap Y ≤ K)
    (residual : sharedCost large wide z w path N ≤ L)
    (tail : ∑ Y ∈ RunChain.tail R N 46, jointCharge large wide z w path Y ≤ T)
    (fit : K + L + T ≤ 292563/1000000) :
    woLate2 Q r F R A B N ≤ 13/10 - 1601/1600 := by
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
  apply late_pow large wide z w path hp hN
  rw [← sum_filter_add_sum_filter_not _ (TailEmpty 46) (jointCharge large wide z w path)]
  refine le_trans (add_le_add (le_trans ?_ (add_le_add total hx)) tail) fit
  rw [← sum_add_distrib]
  refine sum_le_sum fun Y _ => ?_
  exact sub_le_iff_le_add'.mp (le_max_left _ _)


include hp in
theorem late_root_shared (orient : w 9 = true) {N : ℕ} (hn : N ≤ 46)
    (hcost : sharedCost large wide z w path N ≤ 25539/100000) :
    woLate2 Q r F R A B N ≤ 13/10 - 1601/1600 := by
  have hc := middle_mass large wide z w path hp orient R N
  have hz : ∑ Y ∈ RunChain.tail R N 46, jointCharge large wide z w path Y = 0 := by
    apply sum_eq_zero
    intro Y hy
    apply charge_terminal
    exact fun he => (mem_filter.mp hy).2 (fun i hi => he i (by omega))
  refine late_part large wide z w path hp hn (fun Y => (chainD).mass (readDay Y) 36 9 ∅)
    ?_ hc hcost hz.le (by norm_num)
  intro Y hy
  simpa only [PinFlow.Route.price,sdiff_empty] using empty_bundle_le large wide z w path hp hy

include hp in
theorem core_of_root_shared (target : RootSharedTarget)
    {roots : ℕ → Finset Site} (hs : ∀ t, roots t ⊆ R t) {n : ℕ} (hn : n ≤ 46) :
    GC Q r F roots A B n 0 ∅ ≤ 13/10 := by
  refine core_skip_of_oriented large wide z w path hp ?_ hs hn
  intro v hv
  exact late_root_shared large wide z v (Reflect.path v) (Reflect.path_step v) hv le_rfl
    (target large wide z v hv)

#print axioms core_of_root_shared
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
