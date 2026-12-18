import Alias29ContactsScale
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
variable {H X : Type} [Fintype H] [DecidableEq H] [Fintype X] [DecidableEq X]
  {u : ℕ} (p : X → Path) (key : X → Fin u) (v : Word44)

theorem normalizedLast (hu : Width u) (hw : ((fromRoute v).site 0).val < u)
    {c : ℚ} (hc : 0 < c) {F : Next}
    (last : ∀ s i, i ≤ 65 → endPrice (Fintype.card H) c s i / c ≤ F s i) :
    Good (H:=H) p key v (unitTerms p v c hc.le) 11 F := by
  intro g o S M old i hi
  have a := lastGood p key v hu hw hc.le (F:=fun s j => c*F s j)
    (fun s j h => (div_le_iff₀ hc).mp (last s j h) |>.trans_eq (mul_comm _ _)) o S M old i hi
  simp_rw [valueScale] at a
  rw [←mul_sum,mul_left_comm (∏ j, M j) c] at a
  exact le_of_mul_le_mul_left a hc

theorem normalized (hu : Width u) (hw : ((fromRoute v).site 0).val < u)
    (auth : Authentic p key) (card : Fintype.card X = u*2^44) (hq : Fintype.card H ≤ 28)
    (x : Word44 → ℚ) (hx : ∀ w, 0 ≤ x w)
    {c : ℚ} (hc : 0 < c) (small : x v ≤ c)
    {F : ℕ → Next} (nz : ∀ b ≤ 11, ∀ s j, 0 ≤ F b s j)
    (price : ∀ b < 11, Step H u b (F b) (F (b+1)))
    (last : ∀ s i, i ≤ 65 → endPrice (Fintype.card H) c s i / c ≤ F 11 s i) :
    avg (fun a : H → X => avg (fun y : Strip H =>
      (localPrefix (paths (p ∘ a)) (stripDigits y) (fun _ _ => false)
        (guardData (p ∘ a)) x hx).bound v)) ≤
    x v * (ownerNumerator u (Fintype.card H) (F 0) / (u:ℚ)^Fintype.card H) := by
  have q : Good (H:=H) p key v (unitTerms p v c hc.le) 0 (F 0) := allBlocks hu hw (fun a => by rw [auth.1];exact (key a).isLt) hq nz price
    (normalizedLast p key v hu hw hc last) 0 (by decide)
  have z := ownerSum p key v _ hu auth q
  simp_rw [←tie p v _ x hx]
  simp_rw [valueScale]
  rw [avgTimes]
  refine mul_le_mul_of_nonneg_left (le_trans (avgMono (fun a => valueUp p v (hx v) hc.le small a 0 16)) ?_) (hx v)
  rw [avg,Fintype.card_fun,card,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_pow,←pow_mul]
  refine (div_le_div_of_nonneg_right z (by positivity)).trans_eq ?_
  rw [mul_comm ((2:ℚ)^_),mul_div_mul_right _ _ (by positivity)]
#print axioms normalized
end
end Short2755.Primary.RootGame.Alias29.Reentry
