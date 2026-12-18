import Uniform2754OutsideTripleDestinationTransfer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
open Finset Contacts PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

/-- Count-indexed guard price. J is an upper bound on the number of off
helpers whose last release took place in the ninth ordinary word. -/
def guard (q z J : ℕ) :=
  let j := min (q-z) J
  ∑ t : Column, PhysicalRanks.uniform t * ∑ m : Masks.Mask, Masks.sign m *
    ((PhysicalRanks.price (oneKey t m) 0 (1/2048))^(q-z-j) *
     (PhysicalRanks.price (oneKey t m) 0 (4/2048))^j *
     (PhysicalRanks.price (oneKey t m) 1 0)^z)

variable {H X : Type} [Fintype H] [DecidableEq H]
def live (C : Finset H) (i : H) : ℚ := if i∈C then 1 else 0
def offPrice (C P : Finset H) (i : H) : ℚ :=
  if i∈C then 0 else if i∈P then 4/2048 else 1/2048

theorem group (x : Site) (C P : Finset H) (J : ℕ) (sub : P ⊆ univ \ C)
    (num : P.card = min (Fintype.card H-C.card) J) :
    singlePrice x (live C) (offPrice C P) = guard (Fintype.card H) C.card J := by
  unfold singlePrice guard
  simp only [onePrice]
  refine sum_congr rfl fun t _ => congrArg _ ?_
  refine sum_congr rfl fun m _ => congrArg _ ?_
  let f := fun i => PhysicalRanks.price (oneKey t m) (live C i) (offPrice C P i)
  have l (i) (hi : i ∈ (univ \ C) \ P) : f i =
      PhysicalRanks.price (oneKey t m) 0 (1/2048) := by
    simp only [f,live,offPrice,if_neg (mem_sdiff.mp (mem_sdiff.mp hi).1).2,
      if_neg (mem_sdiff.mp hi).2]
  have u (i) (hi : i ∈ P) : f i = PhysicalRanks.price (oneKey t m) 0 (4/2048) := by
    simp only [f,live,offPrice,if_neg (mem_sdiff.mp (sub hi)).2,if_pos hi]
  have h (i) (hi : i ∈ C) : f i = PhysicalRanks.price (oneKey t m) 1 0 := by
    simp only [f,live,offPrice,if_pos hi]
  change (∏ i,f i) = _
  rw [←prod_sdiff (subset_univ C),←prod_sdiff sub,prod_congr rfl l,prod_congr rfl u,
    prod_congr rfl h,prod_const,prod_const,prod_const,card_sdiff_of_subset sub,
    card_sdiff_of_subset (subset_univ C),card_univ,num]

theorem aggregate [DecidableEq X] (p : X → Path) (S : H → Finset X) (x : Site)
    (M δ : H → ℚ) (C P : Finset H) (J : ℕ) (sub : P ⊆ univ \ C)
    (num : P.card ≤ J)
    (b : ∀ i, Quote p (S i) x (M i) (live C i) (offPrice C P i) (δ i)) :
    (∑ y ∈ Fintype.piFinset S, momentAt x (sitesOf p y) 1) ≤
      (∏ j,M j) * guard (Fintype.card H) C.card J := by
  have h : P.card ≤ Fintype.card H-C.card := by
    simpa only [card_sdiff_of_subset (subset_univ _),card_univ] using card_le_card sub
  obtain ⟨D,inc,off,size⟩ := exists_subsuperset_card_eq sub (le_min h num) (by
    rw [card_sdiff_of_subset (subset_univ C),card_univ];exact min_le_left _ _)
  rw [←group x C D J off size]
  apply transfer p S x M (live C) (offPrice C D) δ
  intro i
  refine ⟨(b i).mass,(b i).center,?_,?_⟩
  · intro s hs
    apply (b i).side s hs |>.trans
    apply mul_le_mul_of_nonneg_left _ ((Nat.cast_nonneg _).trans (b i).mass)
    have e : offPrice C P i ≤ offPrice C D i := by
      by_cases j : i ∈ P
      · simp [offPrice,j,inc j]
      simp only [offPrice,if_neg j]
      split_ifs <;> norm_num
    exact add_le_add_left e _
  unfold live offPrice
  split_ifs <;> norm_num

#print axioms aggregate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
