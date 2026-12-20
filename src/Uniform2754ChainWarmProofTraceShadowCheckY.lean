import Uniform2754ChainWarmProofTraceShadowHead
import Uniform2754ChainWarmProofTraceShadowCompare

namespace WarmCore.Intake.Shadow.AgePoly
open Finset
set_option exponentiation.threshold 2048

variable {σ : Type} (src : ℕ → ℕ → σ) (A : σ → ℕ → ℕ)

def headWord (early : Bool) (a b D B : ℕ) :=
  if early then A (src D 0) 0 * (a*(1+2*B))^D else productSum src A a b D B

def headMass (early : Bool) (a b D : ℕ) :=
  if early then A (src D 0) 0 * pack a b D 0 0 1 else mass src A a b D

def headDigit (early : Bool) (a b D r : ℕ) :=
  if early then A (src D 0) 0 * lane a b D 0 0 r else denseLane src A a b D r

def packet (early : Bool) (a b U M B : ℕ) :=
  ∑ v ∈ range (M+1), B^v * (multiplier b v * headWord src A early a b (U-v) B)

def support (early : Bool) :=
  ∀ c C d, (if early then C ≠ 0 ∨ d ≠ 0 else 9 < c) → A (src c C) d = 0

theorem plane_digit {a : ℕ} (ha : 0 < a) (N base b D v r : ℕ)
    (hD : base+D ≤ N) (S : ℚ) {early : Bool} (hs : support src A early) :
    agePlane N base src ((b : ℚ)/a) (fun x d => (A x d : ℚ)/S) (D+v) v r =
      (headDigit src A early a b D r : ℚ) / (a : ℚ)^D / S := by
  cases early
  · simp only [support, Bool.false_eq_true, if_false] at hs
    rw [plane_dense _ _ _ _ _ _ _ _ hD (by
      intro c C d hc
      simp [hs c C d hc])]
    exact (dense_scale src A ha _ _ _ _).symm
  · simp only [support, if_true] at hs
    rw [plane_single _ _ _ _ _ _ _ _ hD (by
      intro c C d hc
      simp [hs c C d hc])]
    rw [← lane_scale ha]
    simp only [headDigit, if_true, Nat.cast_mul, Nat.add_zero]
    ring

end WarmCore.Intake.Shadow.AgePoly
