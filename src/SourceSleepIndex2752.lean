import RetainTariffProof2752
import Uniform2754ChainRadiusProofJointLanePolynomial

/-! SourceLean2752.md, A single central coefficient for the entire Walk tariff. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots
open Finset Polynomial
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open RetainPacked2752.Products
open RetainPacked2752 (descend)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
noncomputable section

def stepWord (a : ℕ) : Polynomial ℕ := C 2048 + C a * Polynomial.X

def reverseRow (N : ℕ) (f : ℕ → ℕ) := seriesTo N (fun i => f (N-i))

theorem stepWord_coeff (a N y : ℕ) (P : Polynomial ℕ) (hy : y < N) :
    (stepWord a * P).coeff (N-y) =
      2048 * P.coeff (N-y) + a * P.coeff (N-(y+1)) := by
  rw [stepWord, add_mul, coeff_add, coeff_C_mul,
    show C a * Polynomial.X * P = C a * (P * Polynomial.X^1) by ring,
    coeff_C_mul, coeff_mul_X_pow', if_pos (by omega),
    show N-y-1 = N-(y+1) by omega]

theorem sleepIndex (N : ℕ) (f : ℕ → ℕ) (n k y : ℕ) (hk : k ≤ n) (hy : y+n ≤ N) :
    (stepWord 1 ^ (n-k) * stepWord 8 ^ k * reverseRow N f).coeff (N-y) =
      sleepy f n k y := by
  induction n generalizing k y with
  | zero =>
    have : k = 0 := by omega
    subst k
    simp only [Nat.sub_zero, pow_zero, one_mul, reverseRow, seriesToCoeff _ _ _ (Nat.sub_le N y),
      show N-(N-y) = y by omega, sleepy]
  | succ n ih =>
    cases k with
    | zero =>
      rw [show stepWord 1 ^ (n+1-0) * stepWord 8 ^ 0 * reverseRow N f =
          stepWord 1 * (stepWord 1 ^ (n-0) * stepWord 8 ^ 0 * reverseRow N f) by
            simp only [Nat.sub_zero, pow_succ]; ring,
        stepWord_coeff _ N y _ (by omega), ih 0 y (by omega) (by omega),
        ih 0 (y+1) (by omega) (by omega), sleepy] <;> simp
    | succ k =>
      rw [show stepWord 1 ^ (n+1-(k+1)) * stepWord 8 ^ (k+1) * reverseRow N f =
          stepWord 8 * (stepWord 1 ^ (n-k) * stepWord 8 ^ k * reverseRow N f) by
            rw [Nat.succ_sub_succ_eq_sub, pow_succ]; ring,
        stepWord_coeff _ N y _ (by omega), ih k y (by omega) (by omega),
        ih k (y+1) (by omega) (by omega), sleepy] <;> simp

#print axioms stepWord_coeff
#print axioms sleepIndex
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots
