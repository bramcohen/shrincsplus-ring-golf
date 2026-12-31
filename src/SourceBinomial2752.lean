import SourceScans2752
import Uniform2754RimArithmeticDefPack

/-! SourceLean2752.md, Exact dyadic terminal path. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.PackedRow.MenuDP
open Polynomial
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

namespace FoldFees
open RetainBatch2752 (Batch value append_eq expand expand_eq radix_eq)

open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic (packed_digit)

def chooseWeight (A B n q r d u v z : ℕ) :=
  A.choose u * 4^u * (B.choose v * 2^v * (n.choose z * r^z * d^(q-z)))

def binomialPoly (A B n q r d : ℕ) : Polynomial ℕ :=
  ∑ u ∈ range (A+1), ∑ v ∈ range (B+1), ∑ z ∈ range (n+1),
    C (chooseWeight A B n q r d u v z) * X^(u+v+z)

def binomialWord (A B n q r d R : ℕ) :=
  (4*R+1)^A * ((2*R+1)^B * ((r*R+d)^n * d^(q-n)))

theorem binomial_eval (A B n q r d R : ℕ) (hn : n ≤ q) :
    (binomialPoly A B n q r d).eval R = binomialWord A B n q r d R := by
  simp only [binomialPoly, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C]
  rw [binomialWord, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [add_pow (2*R) 1 B, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [add_pow (r*R) d n, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hd : d^(q-z) = d^(n-z) * d^(q-n) := by
    rw [mem_range] at hz
    rw [← pow_add, show n-z+(q-n) = q-z by omega]
  simp only [chooseWeight, hd, mul_pow, pow_add, one_pow, Nat.cast_id]
  ring

def prefixDigit (A B n q r d : ℕ) :=
  let b := (binomialWord A B n q r d 1).log2 + 1
  let word := binomialWord A B n q r d (2^b)
  fun t => (word >>> (b*t)) % (2^b)

theorem prefixDigit_eq (A B n q r d t : ℕ) (hn : n ≤ q) :
    prefixDigit A B n q r d t = (binomialPoly A B n q r d).coeff t := by
  let P := binomialPoly A B n q r d
  have hb : P.eval 1 < 2^((P.eval 1).log2+1) := Nat.lt_log2_self
  have h := packed_digit t _ P hb
  unfold P at h
  simp only [binomial_eval A B n q r d _ hn, ← pow_mul] at h
  simp only [prefixDigit, Nat.shiftRight_eq_div_pow]
  exact h

#print axioms binomial_eval
#print axioms prefixDigit_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
