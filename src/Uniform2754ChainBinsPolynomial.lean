import Uniform2754ChainBinsHigh
import Mathlib.Algebra.Polynomial.Degree.Operations
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000

def dot (p : Polynomial ℕ) (n : ℕ) (f : ℕ → ℚ) (j : ℕ) :=
  ∑ i ∈ range (n+1), (p.coeff i:ℚ)*f (j+i)

theorem dotMul (a b n : ℕ) (p : Polynomial ℕ) (h : p.natDegree ≤ n) (f : ℕ → ℚ) (j : ℕ) :
    dot ((C a + C b * Polynomial.X)*p) (n+1) f j = a*dot p n f j + b*dot p n f (j+1) := by
  rw [add_mul,mul_assoc,mul_comm Polynomial.X, dot]
  simp only [coeff_add,coeff_C_mul,Nat.cast_add,Nat.cast_mul,add_mul,sum_add_distrib]
  congr 1
  · rw [sum_range_succ,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h (Nat.lt_succ_self _))]
    simp [dot,mul_sum,mul_assoc]
  rw [sum_range_succ',dot,mul_sum]
  simp only [coeff_mul_X,coeff_mul_X_zero,Nat.cast_zero,mul_zero,zero_mul,add_zero]
  apply sum_congr rfl
  intro i _
  rw [show j+(i+1)=j+1+i by omega,mul_assoc]

theorem deg (a b n : ℕ) :
    ((C a + C b * Polynomial.X)^n : Polynomial ℕ).natDegree ≤ n := by
  have h : (C a + C b * Polynomial.X : Polynomial ℕ).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · simp
    exact (natDegree_C_mul_le _ _).trans (by simp)
  simpa using natDegree_pow_le_of_le n h

theorem weightedDot (a b k m : ℕ) (f : ℕ → ℚ) (j : ℕ) :
    mix (15/16) (1/16) (a/32768) (b/32768) k m f j =
    dot ((C 15+Polynomial.X)^k * (C a+C b*Polynomial.X)^m) (k+m) f j / (16^k * 32768^m) := by
  induction k generalizing j with
  | zero =>
    simp only [mix,conv,pow_zero,one_mul,zero_add]
    induction m generalizing j with
    | zero => simp [conv,dot]
    | succ m ih =>
      rw [conv];dsimp only
      rw [ih,ih,pow_succ' (_ + _ : Polynomial ℕ),dotMul _ _ m _ (deg a b m),pow_succ]
      ring
  | succ k ih =>
    have h : (((C 15+Polynomial.X)^k * (C a+C b*Polynomial.X)^m) : Polynomial ℕ).natDegree ≤ k+m :=
      natDegree_mul_le_of_le (by simpa using deg 15 1 k) (deg a b m)
    have e := dotMul 15 1 _ _ h f j
    simp only [map_one,one_mul,Nat.cast_one,Nat.cast_ofNat] at e
    change 15/16 * mix (15/16) (1/16) (a/32768) (b/32768) k m f j + 1/16 * mix (15/16) (1/16) (a/32768) (b/32768) k m f (j+1) = _
    rw [ih,ih,pow_succ' (_ + _ : Polynomial ℕ),mul_assoc (C 15+Polynomial.X),Nat.succ_add,e,pow_succ]
    ring

def liveUnits (u b : ℕ) := 16-2^(starts u b)
def stopUnits (u b : ℕ) := 24*(4-starts u b)-liveUnits u b

theorem units (u b : ℕ) :
    (no u b = (stopUnits u b:ℚ)/32768) ∧ (yes u b = (liveUnits u b:ℚ)/32768) := by
  have h : starts u b ≤ 4 := by unfold starts;split_ifs <;> decide
  unfold stopUnits liveUnits no yes
  generalize starts u b = x at *
  interval_cases x <;> norm_num

theorem overflowEq (u b : ℕ) (d : ℚ) (T : ℕ → ℚ) (k m : ℕ) :
    overflow u b d T k m =
      (∑ i ∈ range (k+m+1), (((C 15+Polynomial.X)^k * (C (stopUnits u b)+C (liveUnits u b)*Polynomial.X)^m :
        Polynomial ℕ).coeff i : ℚ) * survivalCost d T k m i) / (16^k * 32768^m) := by
  rw [overflow,(units u b).1,(units u b).2,weightedDot,dot]
  simp only [zero_add]

#print axioms overflowEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
