import Uniform2754HighSourceOrderedEventOrdWordCapRow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open Finset RunChain ForestMass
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


/-- Convert a core bound to the unnormalised price used by setrecR. -/
theorem price_of_core (roots : ℕ → Finset Site)
    (hc : GC Q r F roots A B 46 0 ∅ ≤ 13/10) :
    VrecR Q r roots 46 0 ∅ ≤ PP F roots 0 * (13/10) := by
  have hr := rateOK large wide z
  have ha : ∀ t, (F t)⁻¹ ≤ 1 + A t := by
    intro t
    exact sub_le_iff_le_add'.mp (le_max_left _ _)
  have hb : ∀ t, (Q * r t + F (t+1))⁻¹ ≤ 1 + B t := by
    intro t
    exact sub_le_iff_le_add'.mp (le_max_left _ _)
  have ha0 : ∀ t, 0 ≤ A t := fun _ => le_max_right _ _
  have hb0 : ∀ t, 0 ≤ B t := fun _ => le_max_right _ _
  have he : F 46 = Q * r 46 := Frow_46 _
  have hp : 0 < F 46 := by rw [he]; exact positive large wide z
  rw [VrecR_eq_norm Q r F roots he hp.ne' (fun t ht => Frow_rec _ ht)
    (fun t _ => hr.hκ t) 46 0 ∅ rfl,card_empty,pow_zero,one_mul]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun t _ => pow_nonneg (hr.hF t) _)
  exact (DnR_le_DU hr roots ha hb0 hb 46 0 ∅).trans
    ((DU_le_core_empty hr roots ha0 hb0 46).trans hc)

#print axioms price_of_core
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
