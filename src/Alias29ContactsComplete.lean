import Alias29ContactsGuardEnd
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
variable {H X : Type} [Fintype H] [DecidableEq H] [Fintype X] [DecidableEq X]
  {u : ℕ} (p : X → Path) (key : X → Fin u) (v : Word44)

theorem complete (hu : Width u) (hw : ((fromRoute v).site 0).val < u)
    (auth : Authentic p key) (card : Fintype.card X = u*2^44) (hq : Fintype.card H ≤ 28)
    (x : Word44 → ℚ) (hx : ∀ w, 0 ≤ x w)
    {F : ℕ → Next} (nz : ∀ b ≤ 11, ∀ s j, 0 ≤ F b s j)
    (price : ∀ b < 11, Step H u b (F b) (F (b+1)))
    (last : ∀ s i, i ≤ 65 → endPrice (Fintype.card H) (x v) s i ≤ F 11 s i) :
    avg (fun a : H → X => avg (fun y : Strip H =>
      (localPrefix (paths (p ∘ a)) (stripDigits y) (fun _ _ => false)
        (guardData (p ∘ a)) x hx).bound v)) ≤
    ownerNumerator u (Fintype.card H) (F 0) / (u:ℚ)^Fintype.card H := by
  have q : Good (H:=H) p key v (terms p v (x v) (hx v)) 0 (F 0) := allBlocks hu hw (fun a => by rw [auth.1];exact (key a).isLt) hq nz price
    (lastGood p key v hu hw (hx v) last) 0 (by decide)
  have z := ownerSum p key v _ hu auth q
  simp_rw [←tie p v _ x hx]
  rw [avg,Fintype.card_fun,card,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_pow,←pow_mul]
  refine (div_le_div_of_nonneg_right z (by positivity)).trans_eq ?_
  rw [mul_comm ((2:ℚ)^_),mul_div_mul_right _ _ (by positivity)]
#print axioms complete
end
end Short2755.Primary.RootGame.Alias29.Reentry
