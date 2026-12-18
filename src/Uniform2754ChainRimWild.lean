import Uniform2754ChainRimProfile
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
namespace Uniform2754.ChainRimWild
open Finset
variable {H : Type} [DecidableEq H]

def charge (n j : ℕ) : ℕ :=
  let k := min n 3
  2^j * ∑ i ∈ range (k+1), k.choose i * (if i ≤ j then (n-i).choose (j-i) else 0)

theorem count (U B : Finset H) (h : B ⊆ U) (j : ℕ) :
    (∑ S ∈ U.powersetCard j, 2^(S ∩ B).card : ℕ) =
      ∑ i ∈ range (B.card+1), B.card.choose i *
        (if i ≤ j then (U.card-i).choose (j-i) else 0) := by
  have eq (S : Finset H) :
      (2^(S ∩ B).card:ℕ) = ∑ T ∈ B.powerset, if T ⊆ S then 1 else 0 := by
    have f : (B.powerset.filter fun T => T ⊆ S) = (S ∩ B).powerset := by
      ext T
      simp only [mem_filter,mem_powerset,subset_inter_iff,and_comm]
    rw [←sum_filter,f,sum_const,card_powerset,smul_eq_mul,mul_one]
  simp_rw [eq]
  rw [sum_comm,sum_powerset]
  apply sum_congr rfl
  intro i _
  rw [←card_powersetCard,←smul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro T m
  obtain ⟨sub,rfl'⟩ := mem_powersetCard.mp m
  rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  split
  · rw [card_filter_powersetCard_subset T U j (sub.trans h) (by omega),rfl']
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro S p
    obtain ⟨p,q⟩ := mem_filter.mp p
    have := (mem_powersetCard.mp p).2
    have := card_le_card q
    omega

theorem major (U B : Finset H) (h : B ⊆ U) (s : B.card ≤ 3) (n j : ℕ)
    (hU : U.card ≤ n) (p : H → ℚ)
    (hp : ∀ i ∈ U, 0 ≤ p i)
    (hr : ∀ i ∈ U, p i ≤ if i ∈ B then 4 else 2) :
    (∑ S ∈ U.powersetCard j, ∏ i ∈ S,p i) ≤ (charge n j:ℚ) := by
  have sub : B.card ≤ min n 3 := le_min ((card_le_card h).trans hU) s
  calc
    _ ≤ ((2^j * ∑ S ∈ U.powersetCard j, 2^(S ∩ B).card:ℕ):ℚ) := by
      push_cast
      rw [mul_sum]
      apply sum_le_sum
      intro S m
      obtain ⟨g,e⟩ := mem_powersetCard.mp m
      have r : (S.filter fun i => i ∈ B) = S ∩ B := by ext; simp
      rw [←e,←r,←prod_const,←prod_const,prod_filter,←prod_mul_distrib]
      exact prod_le_prod (fun i f => hp i (g f)) fun i f => by
        specialize hr i (g f)
        split_ifs at * <;> norm_num at * <;> exact hr
    _ ≤ _ := by
      rw [count U B h]
      apply Nat.cast_le.mpr
      apply Nat.mul_le_mul_left
      refine le_trans (sum_le_sum_of_subset (range_mono (Nat.succ_le_succ sub))) ?_
      apply sum_le_sum
      intro i _
      apply Nat.mul_le_mul (Nat.choose_le_choose i sub)
      split
      · exact Nat.choose_le_choose _ (Nat.sub_le_sub_right hU _)
      exact le_rfl

