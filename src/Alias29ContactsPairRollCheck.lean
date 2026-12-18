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

theorem Roll.check (k : Fin 3) (seen : Bool) (h : Roll (Event.width k) q (2^192) blast burst cut B)
    (p : firstSum (Event.width k) q seen (B 0 false) ≤ proposed k.val q * (Event.width k)^q) :
    Checked k q seen := by
  have t := exactProof (H:=Fin q) (Event.width k)
  refine ⟨exactFee _,⟨fun _ _ _ _ => t.zero ..,fun _ l _ _ _ _ => t.step _ l _ _ _⟩,
    (h.scalar (widthOK k) (by positivity) seen).trans ?_⟩
  have y : 0 < Event.width k := by
    have z := widthOK k
    rcases z with z|z|z <;> omega
  have e : starting (Event.width k) q seen (bill (2^192) (B 0 false)) =
      (firstSum (Event.width k) q seen (B 0 false):ℚ) / (Event.width k:ℚ)^q / (2:ℚ)^192 := by
    simp only [starting,firstSum,bill,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,sum_div]
    apply sum_congr rfl
    intro l _
    ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast p
#print axioms Roll.check
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
