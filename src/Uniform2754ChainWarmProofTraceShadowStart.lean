import Uniform2754ChainWarmProofTraceShadowEarly
import Uniform2754ChainWarmProofTraceShadowCharge

namespace WarmCore.Intake.Shadow
open Finset
set_option exponentiation.threshold 2048

variable {σ : Type} {size : σ → ℕ} {x : σ}
    (cell : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ)
    (hc : ∀ k i g c F G C, size (cell k i g c F G C) = k+i+g+c)
    (l i g F G : ℕ) (hx : size x = l+i+g) (hl : l ≤ 9)
    {k e : ℕ} (he : e ≤ 1) (hk : k+e ≤ l)
    {a b : ℕ} (ha : 0 < a) (hρ : 1 ≤ (b : ℚ)/a)
    (A : σ → ℕ → ℕ) (D : Sheet) (S : ℚ)
    (hz : ∀ k i g F G c C d, c ≠ 0 ∨ C ≠ 0 ∨ d ≠ 0 → A (cell k i g c F G C) d = 0)

def initialWeight (a b : ℕ) (A : σ → ℕ → ℕ) (n t h : ℕ) :=
  A (cell (l-n) i (g+t) 0 F (G+h) 0) 0 * (a^(9-(n-t)) * AgePoly.multiplier b (n-t)) *
    feedWeight g G t h

def initialWord (a b B : ℕ) (A : σ → ℕ → ℕ) (D : Sheet) :=
  routedPacket B l (initialWeight cell l i g F G a b A) (fun n t => amount (D n t))

include hz hl he hk ha

theorem initial_eq (u : ℕ) :
    (transition cell hc 28 l i g F G hx hρ (slotRate l (armIndex l k e) D)
      (slotRate_nonneg _ _ _)).nextK 28 (fun z d => (A z d : ℚ)/S) u =
    if u = 0 then
      (routed l (initialWeight cell l i g F G a b A) (fun n t => amount (D n t) (2*k+e)) : ℚ) /
        ↑(a^9 * Nat.factorial 9 * 2^500 : ℕ) / S
    else 0 := by
  rw [next_transition hρ cell hc _ _ _ _ _ _ _ (by omega)]
  have zero (k i g F G c C d : ℕ) (h : c ≠ 0 ∨ C ≠ 0 ∨ d ≠ 0) :
      (A (cell k i g c F G C) d : ℚ)/S = 0 := by simp [hz k i g F G c C d h]
  by_cases hu : u = 0
  · simp only [if_pos hu, routed, Nat.cast_sum, sum_div]
    apply sum_congr rfl
    intro n hn
    apply sum_congr rfl
    intro t _
    apply sum_congr rfl
    intro h _
    simp only [mem_range] at hn
    rw [early_age _ _ _ _ (zero _ _ _ _ _) _ _ _, if_pos hu, early_factor ha b (by omega),
      slotRate, armIndex_eq he hk, initialWeight]
    push_cast
    ring
  · rw [if_neg hu]
    apply sum_eq_zero
    intro n _
    apply sum_eq_zero
    intro t _
    apply sum_eq_zero
    intro h _
    rw [early_age _ _ _ _ (zero _ _ _ _ _) _ _ _, if_neg hu, zero_mul]

theorem initial_step {B : ℕ} (hB : 0 < B) (hS : 0 < S) (y : ℕ)
    (guard : initialWord cell l i g F G a b B A D / B^(2*l+1) < B)
    (test : initialWord cell l i g F G a b B A D / B^(2*k+e) % B ≤
      y * (a^9 * Nat.factorial 9 * 2^500)) :
    (transition cell hc 28 l i g F G hx hρ (slotRate l (armIndex l k e) D)
      (slotRate_nonneg _ _ _)).nextK 28 (fun z d => (A z d : ℚ)/S) 0 ≤ (y : ℚ)/S := by
  unfold initialWord at test
  rw [routed_read hB (show 2*k+e < 2*l+1 by omega) _ _ guard] at test
  rw [initial_eq cell hc l i g F G hx hl he hk ha hρ A D S hz, if_pos rfl]
  apply div_le_div_of_nonneg_right _ hS.le
  have hd : 0 < a^9 * Nat.factorial 9 * 2^500 :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos ha) (Nat.factorial_pos _)) (Nat.two_pow_pos _)
  apply (div_le_iff₀ (by exact_mod_cast hd :
    (0 : ℚ) < ↑(a^9 * Nat.factorial 9 * 2^500 : ℕ))).mpr
  exact_mod_cast test

#print axioms initial_eq
#print axioms initial_step
end WarmCore.Intake.Shadow
