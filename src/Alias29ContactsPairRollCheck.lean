import Alias29ContactsPairRoll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 10600
variable {u q s blast burst cut : ℕ} {B : Pricing}
theorem Roll.scalar (hu : Width u) (hs : 0<s) (h : Roll u q s blast burst cut B) (seen : Bool) :
  normalized u seen (exactFee u (H:=Fin q)) ≤ starting u q seen (bill s (B 0 false)) := by
 let F := bill s (B 0 false)
 let f (k : ℕ) := ((u-1:ℕ):ℚ)^(q-k) * F false seen (origin k)
 have z : starting u q seen F = (∑ K : Finset (Fin q), f K.card) / (u:ℚ)^q := by
  rw [←powerset_univ,sum_powerset_apply_card]
  simp [starting,f,nsmul_eq_mul]
 rw [normalized,z,Fintype.card_fin]
 apply div_le_div_of_nonneg_right _ (by positivity)
 apply sum_le_sum
 intro K _
 simp only [Fintype.card_fin,f]
 have a : active blast 0 false (origin K.card) := by
  exact ⟨⟨fun _ => rfl,fun _ => rfl, fun _ => rfl⟩,rfl,Or.inr (Or.inl rfl)⟩
 exact mul_le_mul_of_nonneg_left (h.bound hs hu 11 le_rfl _ _ _ _ (rootFits K) false a) (by positivity)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
