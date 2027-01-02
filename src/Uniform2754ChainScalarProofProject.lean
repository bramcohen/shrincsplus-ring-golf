import Uniform2754ChainScalarProofTransfer
import Uniform2754ChainScalarProofPhysical
namespace Uniform2754.ChainScalarProof
open Short2755.Primary.RootGame.Alias29.Reentry.Partial Finset
open _root_.Alias29
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
noncomputable section

def discounts (D : Rows) : Rates := fun k j i =>
  ∑ d ∈ range 5, D k j i d * (1/25:ℚ)^d

def Good (D : Rows) := ∀ k j i d, 0 ≤ D k j i d

theorem wordNN {D : Rows} (a : Good D) {f : ℕ → ℕ → ℕ → ℚ}
    (b : ∀ d i l, 0 ≤ f d i l) (d k h : ℕ) : 0 ≤ wordStep D f d k h := by
  unfold wordStep wordEval
  exact sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (a ..) (b ..))

def value (f : ℕ → ℕ → ℕ → ℚ) (n d k : ℕ) :=
  ∑ h ∈ range n, eg x h * f d k h

theorem wordValue (D : Rows) (f : ℕ → ℕ → ℕ → ℚ) (n d k : ℕ) :
    value (wordStep D f) n d k = ∑ j ∈ range n, eg x j *
      wordEval D k j (fun i e => value f (n-j) (d+e) i) := by
  unfold value wordStep
  rw [egBinom n (fun j h => wordEval D k j (fun i e => f (d+e) i h))]
  apply sum_congr rfl
  intro j _
  congr 1
  unfold wordEval
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro h _
  ring

theorem singleValue {D : Rows} (a : Good D) (d k j : ℕ)
    (f : ℕ → ℕ → ℚ) (g : ℕ → ℚ) (b : ∀ i e, f i e ≤ (1/25:ℚ)^(d+e)*g i) :
    eg x j * wordEval D k j f ≤ (1/25:ℚ)^d * run (discounts D) g k j := by
  unfold wordEval run discounts
  simp_rw [mul_sum,sum_mul,mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro e _
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (b i e) (a ..)) (egNN _))
  rw [pow_add]
  exact le_of_eq (by ring)

theorem stepCost {D : Rows} (a : Good D) (n d k : ℕ) (hn : n ≤ 78) :
    value (wordStep D terminal) n d k ≤
      (1/25:ℚ)^d * ∑ j ∈ range n, run (discounts D) guard k j := by
  rw [wordValue,mul_sum]
  apply sum_le_sum
  intro j _
  exact singleValue a d k j _ _ fun i e => guardCost _ _ _ (by omega)

theorem bothCost {D : Rows} (a : Good D) (n k : ℕ) (hn : n ≤ 78) :
    eg x k * value (wordStep D (wordStep D terminal)) n 0 k ≤
      ∑ j ∈ range n, ∑ l ∈ range (n-j), pair (discounts D) k j l := by
  rw [wordValue,mul_sum]
  apply sum_le_sum
  intro j _
  apply le_trans (mul_le_mul_of_nonneg_left
    (singleValue a 0 k j _ (fun i => ∑ l ∈ range (n-j), run (discounts D) guard i l)
      (fun i e => stepCost a _ _ _ (by omega))) (egNN k))
  rw [pow_zero,one_mul]
  unfold pair
  simp_rw [←mul_sum]
  apply le_of_eq
  congr 1
  unfold run
  rw [sum_comm (s:=range (n-j))]
  simp_rw [←mul_sum]
#print axioms bothCost
end
end Uniform2754.ChainScalarProof
