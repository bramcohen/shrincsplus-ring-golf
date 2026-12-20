import Uniform2754ChainWarmProofTraceShadowScale

namespace WarmCore.Intake.Shadow.AgePoly
open Finset
set_option exponentiation.threshold 2048

variable {σ : Type} (src : ℕ → ℕ → σ) (A : σ → ℕ → ℕ)

def term (a b c C d B : ℕ) :=
  a^c * (1+2*B)^(c-C) * (1+4*B)^C * ((a+b*B)^d % B^10)

def headSum (P : ℕ → ℕ → ℕ → ℕ) (D : ℕ) :=
  ∑ c ∈ range (min D 9+1), ∑ C ∈ range (min c 1+1), A (src c C) (D-c) * P c C (D-c)

def productSum (a b D B : ℕ) :=
  headSum src A (fun c C d => term a b c C d B) D

def mass (a b D : ℕ) :=
  headSum src A (fun c C d => pack a b c C d 1) D

theorem dense_packed {B : ℕ} (hB : 0 < B) (a b D r : ℕ) (hr : r < 10) :
    Lane B r (productSum src A a b D B) (denseLane src A a b D r) (mass src A a b D) := by
  unfold productSum denseLane mass headSum
  apply Lane.sum
  intro c _
  apply Lane.sum
  intro C _
  exact Lane.scale _ (truncated hB _ _ _ _ _ _ hr)

theorem single_packed {B : ℕ} (hB : 0 < B) (a b D r : ℕ) :
    Lane B r (A (src D 0) 0 * (a*(1+2*B))^D)
      (A (src D 0) 0 * lane a b D 0 0 r) (A (src D 0) 0 * pack a b D 0 0 1) := by
  have e : (a*(1+2*B))^D = pack a b D 0 0 B := by simp [pack, mul_pow]
  rw [e]
  exact Lane.scale _ (packed hB _ _ _ _ _ _)

theorem dense_mass {a b D : ℕ} (ha : a ≤ 2048) (hb : b ≤ 2048) (hD : D ≤ 28)
    (hw : ∀ c C d, A (src c C) d ≤ 2^440) :
    mass src A a b D ≤ 20 * (2^440 * 2^392) := by
  unfold mass headSum
  rw [show 20 * (2^440 * 2^392 : ℕ) = 10 * (2 * (2^440 * 2^392)) by ring]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (show min D 9+1 ≤ 10 by omega))
  apply bound_sum
  intro c hc
  refine le_trans ?_ (Nat.mul_le_mul_right _ (show min c 1+1 ≤ 2 by omega))
  apply bound_sum
  intro C hC
  exact Nat.mul_le_mul (hw _ _ _) (pack_mass ha hb (by omega) (by omega))

#print axioms dense_packed
#print axioms dense_mass
end WarmCore.Intake.Shadow.AgePoly
