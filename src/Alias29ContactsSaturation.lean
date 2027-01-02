import Alias29ContactsRebate
import Alias29ContactsCloud
namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
section
open Finset Contacts Contacts.Masks
variable {K H : Type} [Fintype K] [Fintype H] [DecidableEq H]
def chooseMass (p : H → ℚ) (s : Finset H) := (∏ i ∈ s, p i) * ∏ i ∈ univ \ s, (1 - p i)

theorem priceMix (v : ℚ) (c : HitKey) :
    price c 0 (v/6) = v * price c 0 (1/6) + (1-v) := by unfold price;ring

theorem expandHelpers (p : H → ℚ) (c : HitKey) :
    (∏ h : K ⊕ H, price c (centered K H h) (edge K p h)) =
    ∑ s ∈ (univ : Finset H).powerset, chooseMass p s *
      (price c 1 0 ^ Fintype.card K * price c 0 (1/6) ^ s.card) := by
  rewrite [Fintype.prod_sum_type]
  simp only [centered,edge,Sum.elim_inl,Sum.elim_inr,prod_const,card_univ]
  rewrite [prod_congr (s₁:=(univ : Finset H)) rfl (fun i _ => priceMix (p i) c)]
  rewrite [Finset.prod_add (fun i => p i * price c 0 (1/6)) (fun i => 1-p i),mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [chooseMass,prod_mul_distrib,prod_const]
  ring

theorem activeFirst (p : H → ℚ) :
    packedOne (centered K H) (edge K p) = ∑ s ∈ (univ : Finset H).powerset,
      chooseMass p s * firstCond (Fintype.card K) s.card := by
  rewrite [←onePack 0]
  unfold singlePrice firstCond
  simp_rw [onePrice,expandHelpers,mul_sum]
  rewrite [sum_comm (s:=(univ : Finset H).powerset)]
  refine sum_congr rfl fun i _ => ?_
  rewrite [sum_comm (s:=(univ : Finset H).powerset)]
  refine sum_congr rfl fun m _ => sum_congr rfl fun s _ => ?_
  ring

theorem activeSecond (p : H → ℚ) :
    packedPair (centered K H) (edge K p) = ∑ s ∈ (univ : Finset H).powerset,
      chooseMass p s * secondCond (Fintype.card K) s.card := by
  rewrite [←pairPack 0]
  unfold pairPrice secondCond
  simp_rw [twoPrice,expandHelpers,mul_sum]
  rewrite [sum_comm (s:=(univ : Finset H).powerset)]
  refine sum_congr rfl fun i _ => ?_
  rewrite [sum_comm (s:=(univ : Finset H).powerset)]
  refine sum_congr rfl fun j _ => ?_
  rewrite [sum_comm (s:=(univ : Finset H).powerset)]
  refine sum_congr rfl fun m _ => ?_
  rewrite [sum_comm (s:=(univ : Finset H).powerset)]
  refine sum_congr rfl fun n _ => sum_congr rfl fun s _ => ?_
  ring

#print axioms activeFirst
#print axioms activeSecond
end

open Finset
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
