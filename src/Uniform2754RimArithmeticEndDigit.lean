import Uniform2754RimArithmeticDefPack

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Polynomial Finset
set_option maxHeartbeats 1200000

/-- Horner evaluation in reverse order. The digit of index n-i carries q(i)+s. -/
def reverseDigits (s B : ℕ) (q : ℕ → ℤ) : ℕ → ℕ
  | 0 => (q 0 + s).toNat
  | n+1 => reverseDigits s B q n * B + (q (n+1) + s).toNat

private noncomputable def reversed (s : ℕ) (q : ℕ → ℤ) : ℕ → Polynomial ℕ
  | 0 => C (q 0 + s).toNat
  | n+1 => reversed s q n * X + C (q (n+1) + s).toNat

private theorem reversed_eval (s B : ℕ) (q : ℕ → ℤ) (n : ℕ) :
    (reversed s q n).eval B = reverseDigits s B q n := by
  induction n with
  | zero => simp [reversed,reverseDigits]
  | succ n ih => simp [reversed,reverseDigits,ih]

private theorem reversed_coeff (s : ℕ) (q : ℕ → ℤ) (n k : ℕ) (hk : k ≤ n) :
    (reversed s q n).coeff k = (q (n-k) + s).toNat := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    simp [this,reversed]
  | succ n ih =>
    cases k with
    | zero => simp [reversed]
    | succ k => simp [reversed,ih k (by omega)]

/-- The large product is unsigned. Subtract the offset contribution once,
after extracting the middle digit. Here w is the sum of the coefficients
of the forward polynomial and x is its evaluation at B. -/
def signedDotDigit (n s B x w : ℕ) (q : ℕ → ℤ) : ℤ :=
  ((x * reverseDigits s B q n / B^n % B : ℕ) : ℤ) - (w:ℤ) * s

theorem signedDotDigit_eq (P : Polynomial ℕ) (n s B : ℕ) (q : ℕ → ℤ)
    (hdeg : P.natDegree ≤ n) (hs : ∀ i ≤ n, 0 ≤ q i + s)
    (hB : P.eval 1 * reverseDigits s 1 q n < B) :
    signedDotDigit n s B (P.eval B) (P.eval 1) q =
      ∑ i ∈ range (n+1), (P.coeff i : ℤ) * q i := by
  have hp : (P * reversed s q n).eval 1 < B := by
    rw [eval_mul,reversed_eval]
    exact hB
  have dig := packed_digit n B (P * reversed s q n) hp
  rw [eval_mul,reversed_eval,Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at dig
  have sumP : P.eval 1 = ∑ i ∈ range (n+1), P.coeff i := by
    simpa only [one_pow,mul_one] using eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) 1
  unfold signedDotDigit
  rw [dig,sumP,Nat.cast_sum,Nat.cast_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.cast_mul,reversed_coeff s q n (n-i) (by omega),Nat.sub_sub_self hi',
    Int.toNat_of_nonneg (hs i hi')]
  ring

theorem reverseDigits_le (s : ℕ) (q : ℕ → ℤ) (n : ℕ) (hq : ∀ i ≤ n, |q i| ≤ (s:ℤ)) :
    reverseDigits s 1 q n ≤ (n+1) * (2*s) := by
  have e (i : ℕ) (hi : i ≤ n) : (q i + s).toNat ≤ 2 * s := by
    have h := (abs_le.mp (hq i hi)).2
    omega
  induction n with
  | zero => simpa [reverseDigits] using e 0 (Nat.le_refl _)
  | succ n ih =>
    have b := ih (fun i hi => hq i (by omega)) (fun i hi => e i (by omega))
    rw [reverseDigits,mul_one,Nat.succ_mul]
    exact Nat.add_le_add b (e _ (Nat.le_refl _))

#print axioms signedDotDigit_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
