import Uniform2754IncompleteD1ThinHorner

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (Below vecDigit digitVec)

/-- Keep just the first r survivor rows while evaluating the transform. -/
def thinClip (w n r : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k+1, x =>
    let y := thinClip w n r k (fun i => x (i+1))
    (x 0 % 2^(n*w) + (y + (y <<< (n*w)))) % 2^(r*n*w)

theorem thinClipEq (w n r k : ℕ) (x : ℕ → ℕ) :
    thinClip w n r k x = thinHorner w n k x % 2^(r*n*w) := by
  induction k generalizing x with
  | zero => simp [thinClip,thinHorner]
  | succ k ih =>
    rw [thinClip,thinHorner,ih]
    generalize thinHorner w n k (fun i => x (i+1)) = y
    generalize 2^(r*n*w) = m
    simp only [Nat.shiftLeft_eq]
    rw [Nat.add_mod _ (_+_) m,Nat.add_mod (y%m),Nat.mod_mod,Nat.mod_mul_mod,
      ←Nat.add_mod y (_ * _),←Nat.add_mod]

theorem thinClipRead {w n k b : ℕ} {x : ℕ → ℕ} (pad : k+b+1 ≤ w)
    (src : ∀ i < k, Below w (2^b) (x i)) {r j d : ℕ} (hj : j < r) (hd : d < n) :
    digit w (j*n+d) (thinClip w n r k x) =
      ∑ i ∈ range k, i.choose j * digit w d (x i) := by
  have h := Nat.mul_le_mul_right n (show j+1 ≤ r from hj)
  rw [Nat.succ_mul] at h
  have bound (i : ℕ) (_ : i < r*n) : digit w i (thinHorner w n k x) < 2^w :=
    Nat.mod_lt _ (by positivity)
  rw [thinClipEq,←vecDigit,digitVec bound (by omega)]
  exact (thinHornerRead pad src).2 j d hd

#print axioms thinClipRead
end Uniform2754.D1.Fresh
