import Alias29ContactsRebate
import Alias29ContactsSubsets
namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 450000

theorem firstUpper (k r : ℕ) : firstCond k r ≤ firstCell k (min 4 r) := by
  unfold firstCell
  split
  · rename_i h
    rw [min_eq_right (by omega : r ≤ 4)]
  · exact (centeredRange k r).2.2

theorem deductUpper (k r : ℕ) :
    deduction k (min 4 r) ≤ firstCond k r - secondCond k r := by
  unfold deduction
  split
  · rename_i h
    have e : k=1 := h.1
    have f : r=0 := by omega
    subst k r
    rw [firstCond10,loneSecond]
    norm_num
  split
  · rename_i h
    have e : k=2 := h.1
    have f : r=0 := by omega
    subst k r
    exact doubleCenter.ge
  split
  · rename_i h
    have e : k=1 := h.1
    have f : r=1 := by omega
    subst k r
    exact oneEach.ge
  · exact sub_nonneg.mpr (centeredRange k r).2.1

theorem secondUpper (k r : ℕ) : secondCond k r ≤ secondCell k (min 4 r) := by
  unfold secondCell
  linarith only [firstUpper k r,deductUpper k r]

variable {K H : Type} [Fintype K] [Fintype H] [DecidableEq H]
theorem choosePos (p : H → ℚ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (s : Finset H) :
    0 ≤ chooseMass p s := mul_nonneg (prod_nonneg (fun i _ => (hp i).1))
      (prod_nonneg (fun i _ => sub_nonneg.mpr (hp i).2))

theorem saturatedFirst (p : H → ℚ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    packedOne (centered K H) (edge K p) ≤
    ∑ s ∈ (univ : Finset H).powerset, ((∏ j ∈ s, p j) * (∏ j ∈ univ \ s, (1-p j))) *
      firstCell (Fintype.card K) (min 4 s.card) := by
  rewrite [activeFirst]
  exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (firstUpper ..) (choosePos p hp s)

theorem saturatedSecond (p : H → ℚ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    packedPair (centered K H) (edge K p) ≤
    ∑ s ∈ (univ : Finset H).powerset, ((∏ j ∈ s, p j) * (∏ j ∈ univ \ s, (1-p j))) *
      secondCell (Fintype.card K) (min 4 s.card) := by
  rewrite [activeSecond]
  exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (secondUpper ..) (choosePos p hp s)

#print axioms saturatedFirst
#print axioms saturatedSecond
end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
