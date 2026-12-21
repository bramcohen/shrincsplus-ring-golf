import Uniform2754HighSourceOrderedEventOrdWordRoot
import Uniform2754HighSourceOrderedEventOrdForestNormal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open Finset RunChain ForestMass ForestJoint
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
local notation "KP" => childProd Q r F S

private theorem hA0 (t : ℕ) : 0 ≤ A t := le_max_right _ _
private theorem hB0 (t : ℕ) : 0 ≤ B t := le_max_right _ _

include hp in
theorem normal_le_pow {N : ℕ} (hN : N ≤ 46) : normal R KP N 0 ≤ (2001/2000)^46 := by
  have aux (n t : ℕ) (ht : t+n ≤ 46) : normal R KP n t ≤ (2001/2000)^n := by
    induction n generalizing t with
    | zero => simp [normal]
    | succ n ih =>
      rw [normal,pow_succ']
      refine mul_le_mul ?_ (ih (t+1) (by omega)) (normal_nonneg (rateOK large wide z) (hA0 large wide z) (hB0 large wide z) _ _)
        (by norm_num)
      by_cases h1 : 1 ≤ t
      · have h45 : t ≤ 45 := by omega
        have hroot : R t = {rt path w (t-1)} := if_pos ⟨h1,h45⟩
        rw [hroot,prod_singleton,product_eq P path w hp h45
          (table_eq P path w hp (by omega)),off_rt path w hp h1]
        exact root_K w large wide z h1 h45
      · have hroot : R t = ∅ := if_neg (by omega)
        rw [hroot,prod_empty]
        norm_num
  refine (aux N 0 (by omega)).trans ?_
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2001/2000) hN)

include hp in
theorem normal_le {N : ℕ} (hN : N ≤ 46) : normal R KP N 0 ≤ 21/20 := by
  exact (normal_le_pow large wide z w path hp hN).trans (by norm_num)

def jointCharge {N : ℕ} (Y : Family N) := ForestJoint.joint R B (pinsOf 0 Y) e N

theorem pays_joint_of_normal {N : ℕ} (hN : N ≤ 46) (Y : Family N)
    {c : ℝ} (hc : normal R KP N 0 ≤ c) :
    Pays Q r F R A B Y (c * jointCharge large wide z w path Y) := by
  have h46 : R 46 = ∅ := if_neg (by omega)
  obtain ⟨V, hv, hle⟩ := ForestJoint.pays (rateOK large wide z) (hA0 large wide z) (hB0 large wide z) h46 hN Y
  refine ⟨V,hv,hle.trans (mul_le_mul_of_nonneg_right hc ?_)⟩
  have he : ∀ t x, 0 ≤ e t x := bearing_nonneg (rateOK large wide z) (hB0 large wide z) (table_nonneg (rateOK large wide z) (hA0 large wide z) (hB0 large wide z) 46)
  exact budget_nonneg he (labels_local (hB0 large wide z) he).nonneg _ _ _

include hp in
theorem pays_joint {N : ℕ} (hN : N ≤ 46) (Y : Family N) :
    Pays Q r F R A B Y (21/20 * jointCharge large wide z w path Y) := by
  exact pays_joint_of_normal large wide z w path hN Y (normal_le large wide z w path hp hN)

include hp in
theorem late_le {N : ℕ} (hN : N ≤ 46)
    (hfit : (∑ Y ∈ RunChain.late R N, jointCharge large wide z w path Y) ≤ 5/21) :
    woLate2 Q r F R A B N ≤ 1/4 := by
  apply (Rat.cast_le (K:=ℝ)).mp
  calc
    _ ≤ 21/20 * ∑ Y ∈ RunChain.late R N, jointCharge large wide z w path Y := by
      unfold woLate2
      rw [Rat.cast_sum,mul_sum]
      exact sum_le_sum fun Y _ => (pays_joint large wide z w path hp hN Y).bound (rateOK large wide z) (hA0 large wide z) (hB0 large wide z)
    _ ≤ _ := by push_cast; linarith

#print axioms normal_le_pow
#print axioms normal_le
#print axioms pays_joint
#print axioms late_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
