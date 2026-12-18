import Uniform2754RimArithmeticDefPack

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Polynomial
set_option maxHeartbeats 1200000

/-- Accumulate the even and odd selection counts separately. The doubling
at each level counts both target directions. -/
def polar {R : Type} [Zero R] [Add R] : ℕ → Bool → (List Bool → R) → R
  | 0, odd, g => if odd then 0 else g []
  | n+1, odd, g =>
    let z := polar n odd (fun p => g (false::p)) + polar n (!odd) (fun p => g (true::p))
    z + z

theorem polar_bound (n : ℕ) (odd : Bool) (g : List Bool → ℕ) (m : ℕ)
    (h : ∀ p, p.length = n → g p ≤ m) : polar n odd g ≤ 4^n * m := by
  induction n generalizing odd g with
  | zero =>
    cases odd <;> simp [polar, h [] rfl]
  | succ n ih =>
    have f := ih odd (fun p => g (false::p)) (fun p hp => h _ (by simp [hp]))
    have t := ih (!odd) (fun p => g (true::p)) (fun p hp => h _ (by simp [hp]))
    rw [polar,pow_succ',mul_assoc]
    omega

theorem polar_eval (n : ℕ) (odd : Bool) (g : List Bool → Polynomial ℕ) (B : ℕ) :
    (polar n odd g).eval B = polar n odd (fun p => (g p).eval B) := by
  induction n generalizing odd g with
  | zero => cases odd <;> simp [polar]
  | succ n ih => simp only [polar,eval_add,ih]

theorem polar_coeff (n : ℕ) (odd : Bool) (g : List Bool → Polynomial ℕ) (i : ℕ) :
    (polar n odd g).coeff i = polar n odd (fun p => (g p).coeff i) := by
  induction n generalizing odd g with
  | zero => cases odd <;> simp [polar]
  | succ n ih => simp only [polar,coeff_add,ih]

theorem centerMass (p : Pattern) (c : ℕ) (hp : p.length = 4) (hc : c ≤ 78) :
    (poolPoly p c 0 words).eval 1 ≤ 2025 * (2^16)^78 := by
  rw [poolPoly_eval]
  simp only [packedRanks,mul_one,pow_zero]
  apply weighted_bound
  intro v
  have e := exits_bound 0 p v.1
  rw [hp] at e
  have h := lose_bound 0 p v.1
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2^16) hc)
  apply Nat.pow_le_pow_left
  unfold a b
  omega

theorem polar_digit (g : List Bool → Pattern) (hg : ∀ p, (g p).length = p.length)
    (c i : ℕ) (hc : c ≤ 78) (odd : Bool) :
    polar 4 odd (fun p => packedRanks (g p) c 0 (2^1300)) / (2^1300)^i % (2^1300) =
      polar 4 odd (fun p => (poolPoly (g p) c 0 words).coeff i) := by
  let P := polar 4 odd (fun p => poolPoly (g p) c 0 words)
  have hm : P.eval 1 < 2^1300 := by
    unfold P
    rw [polar_eval]
    apply lt_of_le_of_lt (polar_bound _ _ _ (2025 * (2^16)^78)
      (fun p hp => centerMass _ _ ((hg p).trans hp) hc))
    decide +kernel
  simpa only [P,polar_eval,poolPoly_eval,polar_coeff] using packed_digit i (2^1300) P hm

#print axioms polar_digit
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
