import Uniform2754HighSourceTail
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierEncode.OrderedPrefix
open Finset
noncomputable section
variable {α : Type} [DecidableEq α]

/-- Reserve m ordered marker owners from the eligible cohort. The i ordinary
ABC owners come from its complement within that same cohort. -/
def reservePrice (A : Finset α) (v : α → ℚ) (m i : ℕ) : ℚ :=
  m.factorial * ∑ M ∈ A.powersetCard m, (∏ a ∈ M, v a) * subsetCost (A \ M) v i

private theorem grow (A M : Finset α) (v : α → ℚ) (m i : ℕ)
    (hm : M ∈ A.powersetCard m) :
    (∏ a ∈ M, v a) * subsetCost (A \ M) v i =
      ∑ U ∈ A.powersetCard (m+i), if M ⊆ U then ∏ a ∈ U, v a else 0 := by
  obtain ⟨ma,mc⟩ := mem_powersetCard.mp hm
  rw [subsetCost,mul_sum,←sum_filter]
  have sub (I) (h : I ∈ (A \ M).powersetCard i) := (mem_powersetCard.mp h).1
  have dis (I) (h : I ∈ (A \ M).powersetCard i) : Disjoint M I :=
    disjoint_left.mpr fun _ x y => (mem_sdiff.mp (sub I h y)).2 x
  refine sum_bij (fun I _ => M ∪ I) ?_ ?_ ?_ ?_
  · intro I h
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset ma ((sub I h).trans sdiff_subset),
      by rw [card_union_of_disjoint (dis I h),mc,(mem_powersetCard.mp h).2]⟩,subset_union_left⟩
  · intro I h J g e
    have back (K) (hk : K ∈ (A \ M).powersetCard i) : (M ∪ K) \ M = K := by
      ext a
      simp only [mem_sdiff,mem_union]
      exact ⟨fun x => x.1.resolve_left x.2,fun x => ⟨Or.inr x,(mem_sdiff.mp (sub K hk x)).2⟩⟩
    rw [←back I h,e,back J g]
  · intro U h
    obtain ⟨g,mu⟩ := mem_filter.mp h
    obtain ⟨ua,uc⟩ := mem_powersetCard.mp g
    refine ⟨U \ M,mem_powersetCard.mpr ⟨sdiff_subset_sdiff ua le_rfl,?_⟩,union_sdiff_of_subset mu⟩
    rw [card_sdiff_of_subset mu,uc,mc,Nat.add_sub_cancel_left]
  · exact fun I h => (prod_union (dis I h)).symm

private theorem splitFactor (m i : ℕ) :
    ((m+i).choose m : ℚ) * m.factorial * i.factorial = (m+i).factorial := by
  have e := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m i)
  rw [Nat.add_sub_cancel_left] at e
  exact_mod_cast e

theorem reservePrice_eq (A : Finset α) (v : α → ℚ) (m i : ℕ) :
    reservePrice A v m i * i.factorial = orderedCost A v (m+i) := by
  unfold reservePrice orderedCost
  rw [sum_congr rfl (fun M h => grow A M v m i h),sum_comm]
  have collect (U) (h : U ∈ A.powersetCard (m+i)) :
      (∑ M ∈ A.powersetCard m, if M ⊆ U then ∏ a ∈ U, v a else 0) =
        ((m+i).choose m : ℚ) * ∏ a ∈ U, v a := by
    obtain ⟨ua,uc⟩ := mem_powersetCard.mp h
    have eq : (A.powersetCard m).filter (· ⊆ U) = U.powersetCard m := by
      ext M
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun x => ⟨x.2,x.1.2⟩,fun x => ⟨⟨x.1.trans ua,x.2⟩,x.1⟩⟩
    rw [←sum_filter,eq,sum_const,nsmul_eq_mul,card_powersetCard,uc]
  rw [sum_congr rfl collect,←mul_sum,←splitFactor m i,subsetCost]
  ring

/-- Joining the eligible and ineligible pools supplies exactly the factorial
needed by the census contraction. -/
theorem cohort_join (A B : Finset α) (v : α → ℚ) (m i j : ℕ) :
    reservePrice A v m i * subsetCost B v j * (i+j).factorial =
      orderedCost A v (m+i) * ((i+j).choose i : ℚ) * orderedCost B v j := by
  rw [←reservePrice_eq,orderedCost,←splitFactor i j]
  ring

#print axioms cohort_join
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierEncode.OrderedPrefix
