import Uniform2752InteriorBandAggPaid
import Uniform2752InteriorBandEraseRef

/-! A physical row of remnants, grouped by the gap before
erasure and the erased width. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset Profile
open Uniform2752InteriorBandSieveRef (erasures)
open Uniform2752InteriorBandSieveBinsRef (agg eta keyIn maxGap)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

def atLow (g i l : ℕ) := ∑ d ∈ range 129, if g-d = l then erasures i d else 0

def row (i M b l c : ℕ) := Uniform2752InteriorBandSieveBinsRef.bins i M b l c

theorem row_eq (i M b l c : ℕ) (le : i ≤ M) (key : keyIn M b = true) (lo : l ≤ maxGap M b) :
    row i M b l c = ∑ g ∈ range 129,
      if i ≤ g then agg (M-i) b g c * atLow g i l else 0 := by
  unfold row Uniform2752InteriorBandSieveBinsRef.bins
  rw [if_pos ⟨le,key,lo⟩,list_range]
  refine sum_congr rfl fun g _ => ?_
  rw [list_range,atLow,mul_sum]
  simp only [mul_ite,mul_zero]

theorem paid_row (i M b l c : ℕ) (le : i ≤ M) (key : keyIn M b = true) (lo : l ≤ maxGap M b)
    (A : Finset (Finset Arc)) (valid : ∀ S ∈ A, Valid S)
    (mem : ∀ S ∈ A, group (M-i) b (missing S).card c (profile S))
    (enough : ∀ S ∈ A, i ≤ (missing S).card) :
    ∑ S ∈ A, Family.premium S * (atLow (missing S).card i l : ℚ) ≤
      (row i M b l c : ℚ) / 91 := by
  have into : ∀ S ∈ A, (missing S).card ∈ range 129 :=
    fun S h => mem_range.mpr (box (valid S h)).1
  rw [← sum_fiberwise_of_maps_to into,row_eq i M b l c le key lo,Nat.cast_sum,Finset.sum_div]
  refine sum_le_sum fun g _ => ?_
  let B := A.filter fun S => (missing S).card = g
  by_cases lt : i ≤ g
  · have paid := paid_agg (M-i) b g c B (fun S h => valid S (mem_filter.mp h).1)
      (fun S h => (mem_filter.mp h).2 ▸ mem S (mem_filter.mp h).1)
    rw [if_pos lt,Nat.cast_mul,mul_comm (agg _ _ _ _ : ℚ),mul_div_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left paid (Nat.cast_nonneg (atLow g i l)))
    rw [mul_sum]
    refine le_of_eq (sum_congr rfl fun S h => ?_)
    rw [(mem_filter.mp h).2,mul_comm]
  have empty : B = ∅ := eq_empty_iff_forall_notMem.mpr fun S h =>
    lt ((mem_filter.mp h).2 ▸ enough S (mem_filter.mp h).1)
  unfold B at empty
  rw [empty,sum_empty,if_neg lt,Nat.cast_zero,zero_div]

#print axioms paid_row
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
