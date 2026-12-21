import Uniform2754ChainRepairGapLevyLow
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

/-! One coefficient for each cardinality, with score encoded in the radix. -/
namespace Uniform2754.Levy
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 1500000

variable {α : Type*} [DecidableEq α]

def words (A : Finset α) (w : α → ℕ) (b : ℕ) : ℕ[X] :=
  ∏ i ∈ A, (C (b^w i) * X + 1)

theorem words_coeff (A : Finset α) (w : α → ℕ) (b k : ℕ) :
    (words A w b).coeff k = ∑ S ∈ A.powersetCard k, b^(∑ i ∈ S, w i) := by
  have h (S : Finset α) :
      (∏ i ∈ S, (C (b^w i) * X : ℕ[X])) = C (b^(∑ i ∈ S, w i)) * X^S.card := by
    rw [prod_mul_distrib, ← map_prod,prod_const,prod_pow_eq_pow_sum]
  unfold words
  rw [Finset.prod_add, powersetCard_eq_filter,sum_filter]
  rw [← lcoeff_apply, map_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [lcoeff_apply,prod_const_one,mul_one,h,coeff_C_mul_X_pow]
  simp only [eq_comm (a := k) (b := S.card)]

theorem uniform_coeff (A : Finset α) (w : α → ℕ) (b k e : ℕ)
    (he : ∀ i ∈ A, w i = e) :
    (words A w b).coeff k = A.card.choose k * b^(k*e) := by
  rw [words_coeff,← card_powersetCard,← Nat.nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun S hs => ?_
  have m := mem_powersetCard.mp hs
  rw [sum_congr rfl (fun i hi => he i (m.1 hi)),sum_const,Nat.nsmul_eq_mul,m.2]

theorem split_coeff {A T : Finset α} (w : α → ℕ) (b k e : ℕ)
    (dis : Disjoint A T) (he : ∀ i ∈ T, w i = e) :
    (words (A ∪ T) w b).coeff k =
      ∑ i ∈ range (k+1), T.card.choose i * b^(i*e) * (words A w b).coeff (k-i) := by
  have h : words (A ∪ T) w b = words T w b * words A w b := by
    rw [words,prod_union dis,mul_comm]
    rfl
  rw [h,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_congr rfl fun i _ => by rw [uniform_coeff T w b i e he]

theorem high_count (A : Finset α) (w : α → ℕ) (b k d : ℕ)
    (hb : 2 < b) (hA : A.card.choose k < b-1) :
    ((A.powersetCard k).filter fun S => d ≤ ∑ i ∈ S, w i).card =
    A.card.choose k - ((words A w b).coeff k % b^d) % (b-1) := by
  rw [words_coeff,← card_powersetCard]
  rw [← card_powersetCard] at hA
  rw [low_terms _ _ _ _ hb hA]
  have h := card_filter_add_card_filter_not (s := A.powersetCard k)
    (fun S => (∑ i ∈ S, w i) < d)
  simp only [not_lt] at h
  omega

#print axioms high_count
#print axioms split_coeff
end
end Uniform2754.Levy
