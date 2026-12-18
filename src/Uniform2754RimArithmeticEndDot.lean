import Uniform2754RimArithmeticEndDigit
import Uniform2754RimArithmeticDefDegree

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Finset
set_option maxHeartbeats 1200000

/-- Multiply an entire nonnegative rank kernel by the reversed offset column.
The two packed rank evaluations can be reused for all columns at the same radix. -/
def packedKernelDot (p : Pattern) (c f s B : ℕ) (q : ℕ → ℤ) : ℤ :=
  (32400:ℤ)^(78-c-f) *
    signedDotDigit (c+f) s B (packedRanks p c f B) (packedRanks p c f 1) q

private theorem dot_range (n : ℕ) (g : ℕ → ℤ) :
    (∑ i ∈ range n, g i) = ((List.range n).map g).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [sum_range_succ,List.range_succ,ih]

theorem packedKernelDot_eq (p : Pattern) (c f s B : ℕ) (q : ℕ → ℤ)
    (hs : ∀ i ≤ c+f, 0 ≤ q i + s)
    (hB : packedRanks p c f 1 * reverseDigits s 1 q (c+f) < B) :
    packedKernelDot p c f s B q =
      ((List.range (c+f+1)).map fun i => (kernel p c f i:ℤ) * q i).sum := by
  rw [← poolPoly_eval] at hB
  rw [packedKernelDot, ← poolPoly_eval, ← poolPoly_eval,
    signedDotDigit_eq _ _ _ _ _ (poolPoly_degree p c f words) hs hB,
    Finset.mul_sum, dot_range]
  simp only [poolPoly_coeff,kernel,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]

theorem packedKernelDot_safe (p : Pattern) (c f s B : ℕ) (q : ℕ → ℤ)
    (hp : p.length = 4) (hc : c+f ≤ 78) (hq : ∀ i ≤ c+f, |q i| ≤ (s:ℤ))
    (hB : 2^1536 * (158*s+1) ≤ B) :
    packedKernelDot p c f s B q =
      ((List.range (c+f+1)).map fun i => (kernel p c f i:ℤ) * q i).sum := by
  apply packedKernelDot_eq
  · intro i hi
    have h := (abs_le.mp (hq i hi)).1
    omega
  · have hm := poolPoly_mass p c f hp hc
    rw [poolPoly_eval] at hm
    have hr := (reverseDigits_le s q (c+f) hq).trans
      (Nat.mul_le_mul_right (2*s) (show c+f+1 ≤ 79 by omega))
    apply lt_of_lt_of_le _ hB
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hm))
      (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))

def columnShift (q : ℕ → ℤ) : ℕ → ℕ
  | 0 => (q 0).natAbs
  | n+1 => max (q (n+1)).natAbs (columnShift q n)

theorem columnShift_bound (q : ℕ → ℤ) (n : ℕ) :
    ∀ i ≤ n, |q i| ≤ (columnShift q n : ℤ) := by
  intro i hi
  induction n with
  | zero => simp [show i = 0 by omega, columnShift]
  | succ n ih =>
    rw [columnShift,Nat.cast_max]
    rcases eq_or_lt_of_le hi with h|h
    · subst i
      simp
    · exact le_max_of_le_right (ih (by omega))

/-- An always-safe power-of-two radix for a signed column. A supplied
uniform bound as in packedKernelDot_safe permits more sharing. -/
def safeDot (p : Pattern) (c f : ℕ) (q : ℕ → ℤ) : ℤ :=
  let s := columnShift q (c+f)
  packedKernelDot p c f s (2^(1536 + ((158*s).log2+1))) q

theorem safeDot_eq (p : Pattern) (c f : ℕ) (q : ℕ → ℤ)
    (hp : p.length = 4) (hc : c+f ≤ 78) :
    safeDot p c f q =
      ((List.range (c+f+1)).map fun i => (kernel p c f i:ℤ) * q i).sum := by
  unfold safeDot
  apply packedKernelDot_safe _ _ _ _ _ _ hp hc (columnShift_bound q _)
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_log2_self

#print axioms packedKernelDot_safe
#print axioms safeDot_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
