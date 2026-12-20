import Uniform2754HighSourceOrderedEventOrdForestEarlyCost
import Uniform2754HighSourceOrderedEventOrdForestPays

/-! Uniform normalization for either certified path, for any horizon
at most 46. The remaining joint sum need only fit 5/21. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open ForestMass
noncomputable section
set_option maxHeartbeats 1600000

open ForestJoint RunChain Finset
variable (h : Bool)
local notation "b" => Rows.bits (rows h)
local notation "Z" => Forest.Off

variable (path : ℕ → Site) (hp : ∀ t, path (t+1) = step (path t) ((rows h).bits t))

local notation "R" => fullRoots path b
local notation "Q" => (param.q : ℚ)
local notation "r" => rowR param.u param.z
local notation "F" => Frow (ForestMass.weight param)
local notation "A" => rowA param
local notation "B" => rowB param
local notation "S" => table Q r F R A B 46
local notation "KP" => childProd Q r F S
local notation "e" => bearing Q r F R B S

private theorem hA0 (t : ℕ) : 0 ≤ A t := le_max_right _ _
private theorem hB0 (t : ℕ) : 0 ≤ B t := le_max_right _ _

include hp in
theorem normal_le {N : ℕ} (hN : N ≤ 46) : normal R KP N 0 ≤ 21/20 := by
  have aux (n t : ℕ) (ht : t+n ≤ 46) : normal R KP n t ≤ (2001/2000)^n := by
    induction n generalizing t with
    | zero => simp [normal]
    | succ n ih =>
      rw [normal,pow_succ']
      refine mul_le_mul ?_ (ih (t+1) (by omega)) (normal_nonneg rateOK hA0 hB0 _ _)
        (by norm_num)
      by_cases h1 : 1 ≤ t
      · have h45 : t ≤ 45 := by omega
        have hroot : R t = {rt path b (t-1)} := if_pos ⟨h1,h45⟩
        rw [hroot,prod_singleton,product_eq param path b hp h45
          (table_eq param path b hp (by omega)),off_rt path b hp h1]
        exact root_K h h1 h45
      · have hroot : R t = ∅ := if_neg (by omega)
        rw [hroot,prod_empty]
        norm_num
  refine (aux N 0 (by omega)).trans ?_
  apply le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2001/2000) hN)
  norm_num

def jointCharge {N : ℕ} (Y : Family N) := ForestJoint.joint R B (pinsOf 0 Y) e N

include hp in
theorem pays_joint {N : ℕ} (hN : N ≤ 46) (Y : Family N) :
    Pays Q r F R A B Y (21/20 * jointCharge h path Y) := by
  have h46 : R 46 = ∅ := if_neg (by omega)
  obtain ⟨V, hv, hle⟩ := ForestJoint.pays rateOK hA0 hB0 h46 hN Y
  refine ⟨V,hv,hle.trans (mul_le_mul_of_nonneg_right (normal_le h path hp hN) ?_)⟩
  have he : ∀ t x, 0 ≤ e t x := bearing_nonneg rateOK hB0 (table_nonneg rateOK hA0 hB0 46)
  exact budget_nonneg he (labels_local hB0 he).nonneg _ _ _

include hp in
theorem late_le {N : ℕ} (hN : N ≤ 46)
    (hfit : (∑ Y ∈ RunChain.late R N, jointCharge h path Y) ≤ 5/21) :
    woLate2 Q r F R A B N ≤ 1/4 := by
  apply (Rat.cast_le (K:=ℝ)).mp
  calc
    _ ≤ 21/20 * ∑ Y ∈ RunChain.late R N, jointCharge h path Y := by
      unfold woLate2
      rw [Rat.cast_sum,mul_sum]
      exact sum_le_sum fun Y _ => (pays_joint h path hp hN Y).bound rateOK hA0 hB0
    _ ≤ _ := by push_cast; linarith

#print axioms normal_le
#print axioms pays_joint
#print axioms late_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
