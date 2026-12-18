import Uniform2754ChainScalarProofEmpty
namespace Uniform2754.ChainScalarProof
open Short2755.Primary.RootGame.Alias29.Reentry.Partial Finset
open _root_.Alias29
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
noncomputable section
open Short2755.Primary.RootGame.Alias29
open Contacts Paths Reentry Reentry.Paired
open scoped Classical

theorem table8_nonnegative (k h : ℕ) : 0 ≤ table8 k h := by
  rw [physicalFactor directRealizes]
  exact wordNN directGood (wordNN directGood terminalNN) 0 k h

theorem descSplit (n k h : ℕ) :
    n.descFactorial (k+h) = n.descFactorial k * (n-k).descFactorial h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [←Nat.add_assoc,Nat.descFactorial_succ,ih,Nat.descFactorial_succ,Nat.sub_sub]
    ring

def centerCensus (n k : ℕ) : Fin 3 → ℕ
  | 0 => k
  | 1 => n-k
  | _ => 0

theorem centerQuote (n k : ℕ) :
    reweight8 (centerCensus n k) table8 =
      ∑ h ∈ range (n-k+1), choose8 (1/2048) (n-k) h * table8 k h := by
  simp [reweight8, centerCensus,choose8]

theorem centerPrice (n : ℕ) :
    (∑ k ∈ range (n+1), choose8 (1/2048) n k *
      reweight8 (centerCensus n k) table8) = price physical n := by
  unfold price
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  rw [centerQuote,mul_sum,show n+1-k=n-k+1 by omega]
  apply sum_congr rfl
  intro h _
  rw [physical,descSplit,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose,choose8,choose8,pow_add,div_pow,div_pow]
  push_cast
  field_simp; simp
#print axioms centerPrice
end
end Uniform2754.ChainScalarProof
