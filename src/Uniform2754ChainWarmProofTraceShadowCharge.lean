import Uniform2754ChainWarmProofTraceShadowRoutes
import Uniform2754ChainWarmProofTraceShadowRouted

namespace WarmCore.Intake.Shadow
open Finset
set_option exponentiation.threshold 2048

abbrev Checkpoints := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

def feeWeight (l i g F G : ℕ) (Y : Checkpoints) (u n t h : ℕ) :=
  if onPage (l-n) i (g+t) (G+h) ∧ feedWeight g G t h ≠ 0 then
    Y (l-n) i (g+t) F (G+h) (n-t+u) (n-t) * feedWeight g G t h
  else 0

def feeWord (B l i g F G : ℕ) (Y : Checkpoints) (u : ℕ) (D : Sheet) :=
  routedPacket B l (feeWeight l i g F G Y u) (fun n t => amount (D n t))

def unpackY (Y : Checkpoints) (S : ℚ) (k i g F G U m : ℕ) :=
  (Y k i g F G U m : ℚ) / S

def armIndex (l k e : ℕ) := if e = 1 then l+1+k else k

theorem armIndex_eq {l k e : ℕ} (he : e ≤ 1) (hk : k+e ≤ l) (v : ℕ) :
    slotAmount l (armIndex l k e) v = amount v (2*k+e) := by
  rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
  · simp [slotAmount, armIndex, arm, show k ≤ l by omega]
  · simp [slotAmount, armIndex, arm, show ¬ l+1+k ≤ l by omega, show k ≠ l by omega]

theorem fees_cast (l i g F G k e : ℕ) (he : e ≤ 1) (hk : k+e ≤ l)
    (Y : Checkpoints) (u : ℕ) (D : Sheet) (S : ℚ) :
    fees l i g F G (slotRate l (armIndex l k e) D) (unpackY Y S) u =
      (routed l (feeWeight l i g F G Y u) (fun n t => amount (D n t) (2*k+e)) : ℚ) /
        ↑(2^500 : ℕ) / S := by
  simp only [fees, routed, Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro h _
  unfold feeWeight unpackY slotRate
  rw [armIndex_eq he hk]
  split
  · push_cast
    ring
  · simp

theorem checkFee {B l k e : ℕ} (hB : 0 < B) (he : e ≤ 1) (hk : k+e ≤ l)
    (i g F G : ℕ) (Y : Checkpoints) (u : ℕ) (D : Sheet) (S : ℚ) (hS : 0 < S) (y : ℕ)
    (guard : feeWord B l i g F G Y u D / B^(2*l+1) < B)
    (test : feeWord B l i g F G Y u D / B^(2*k+e) % B ≤ y * 2^500) :
    fees l i g F G (slotRate l (armIndex l k e) D) (unpackY Y S) u ≤ (y : ℚ) / S := by
  unfold feeWord at test
  rw [routed_read hB (show 2*k+e < 2*l+1 by omega) _ _ guard] at test
  rw [fees_cast _ _ _ _ _ _ _ he hk]
  apply div_le_div_of_nonneg_right _ hS.le
  apply (div_le_iff₀ (by exact_mod_cast Nat.two_pow_pos 500 : (0 : ℚ) < ↑(2^500 : ℕ))).mpr
  exact_mod_cast test

#print axioms checkFee
end WarmCore.Intake.Shadow
