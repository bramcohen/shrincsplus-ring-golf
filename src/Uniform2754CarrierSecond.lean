import Uniform2754CarrierHalf
import Uniform2754CarrierRestore

/-! In the second block the old a count x and the fresh displacement v
add to the new b count. The unused demand y is recorded separately. -/
namespace Uniform2754.CarrierDerivative
open Polynomial Finset
noncomputable section

def secondPoly (a b : ℕ) (w : ℕ → ℕ) (z : ℕ → ℕ → ℕ)
    (s : Finset ℕ) (F : ℕ → ℕ → ℕ[X]) :=
  ∑ v ∈ range (b+1), rankPoly a w (F (b-v)) *
    ∑ l ∈ s, C (z v l * 2^l) * (X * C 256)^l

def secondRow (a b : ℕ) (w : ℕ → ℕ) (z : ℕ → ℕ → ℕ)
    (s : Finset ℕ) (p : ℕ → ℕ → ℕ → ℚ) (y : ℕ) :=
  ∑ v ∈ range (b+1), ∑ l ∈ s, (z v l : ℚ) *
    diff l (mix (1/512) a (fun i => w i) (p (b-v))) y

theorem second_enc {H : ℕ} (a b : ℕ) (w : ℕ → ℕ) (z : ℕ → ℕ → ℕ)
    (s : Finset ℕ) {F : ℕ → ℕ → ℕ[X]} {p : ℕ → ℕ → ℕ → ℚ}
    (hp : ∀ x ≤ b, ∀ i ∈ range (a+1), ∀ y, H < y → p x i y = 0)
    (h : ∀ x ≤ b, ∀ i ∈ range (a+1), Enc H (F x i) (liftRow H (p x i))) :
    Enc H (secondPoly a b w z s F) (liftRow H (secondRow a b w z s p)) := by
  have rep := Enc.linear (range (b+1)) (fun _ => 1) (fun v _ =>
    later_slots a w (z v) s (hp (b-v) (Nat.sub_le _ _)) (h (b-v) (Nat.sub_le _ _)))
  have eq : liftRow H (secondRow a b w z s p) =
      fun y => ∑ v ∈ range (b+1), liftRow H (fun u => ∑ l ∈ s, (z v l : ℚ) *
        diff l (mix (1/512) a (fun i => w i) (p (b-v))) u) y := by
    funext y
    simp only [liftRow,secondRow,mul_sum]
  rw [eq]
  simpa only [secondPoly,map_one,Nat.cast_one,one_mul] using rep

def columnCheck (H B n x : ℕ) (q : ℕ → ℕ) :=
  every (fun y => decide (x / B^(H-y) % B ≤ q y * y.factorial * 512^(H-y))) n

theorem column_bound {H B n : ℕ} {F : ℕ[X]} {p : ℕ → ℚ} {q : ℕ → ℕ}
    (h : Enc H F (liftRow H p)) (cap : F.eval 1 < B)
    (ok : columnCheck H B n (F.eval B) q = true)
    (y : ℕ) (hy : y < n) (le : y ≤ H) : p y ≤ q y := by
  have check := of_decide_eq_true (every_true _ ok y hy)
  have bound : ((F.eval B / B^(H-y) % B : ℕ) : ℚ) ≤
      (q y : ℚ) * y.factorial * 512^(H-y) := by exact_mod_cast check
  rw [h.read cap y le,liftRow,unitAt,← mul_assoc,mul_assoc _ ((256:ℚ)^(H-y)),
    ← mul_pow,show (256:ℚ)*2=512 by norm_num] at bound
  have pos : (0:ℚ) < y.factorial := by exact_mod_cast Nat.factorial_pos y
  rw [mul_assoc (q y : ℚ),mul_comm (q y : ℚ)] at bound
  exact le_of_mul_le_mul_left bound (mul_pos pos (pow_pos (by norm_num) _))

#print axioms second_enc
#print axioms column_bound
end
end Uniform2754.CarrierDerivative
