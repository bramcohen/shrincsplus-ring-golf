import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat

/-! Activation uses up a prior release fee. Every other idle fee is
carried unchanged, and the newly observed lanes pay the release product. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

theorem fee_transfer (B N T A : Finset I) (old next release : I → ℚ)
    (cover : N ∪ T = B ∪ A) (off : Disjoint B A)
    (before : ∀ i ∈ B, old i = 1)
    (after : ∀ i ∈ N, next i = 1)
    (step : ∀ i ∈ T, next i = release i)
    (carry : ∀ i ∉ B ∪ A, next i = old i) :
    (∏ i, next i) * (∏ i ∈ A, old i) = (∏ i, old i) * ∏ i ∈ T, release i := by
  have oldEq : ∏ i ∈ B ∪ A, old i = ∏ i ∈ A, old i := by
    rw [prod_union off,prod_eq_one before,one_mul]
  have newEq : ∏ i ∈ B ∪ A, next i = ∏ i ∈ T, release i := by
    rw [←cover]
    calc
      _ = ∏ i ∈ T, next i := by
        symm
        apply prod_subset subset_union_right
        intro i mem no
        exact after i ((mem_union.mp mem).resolve_right no)
      _ = _ := prod_congr rfl step
  have rest : ∏ i ∈ univ \ (B ∪ A), next i = ∏ i ∈ univ \ (B ∪ A), old i :=
    prod_congr rfl fun i hi => carry i (mem_sdiff.mp hi).2
  rw [←prod_sdiff (subset_univ (B ∪ A)),←prod_sdiff (subset_univ (B ∪ A)),
    oldEq,newEq,rest,mul_right_comm]

#print axioms fee_transfer
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
