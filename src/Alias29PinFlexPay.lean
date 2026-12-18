import Alias29PinFlexBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
theorem payNN (hn : ∀ j e,0 ≤ W j e) (k : Bundle8 H) : 0 ≤ pay W k := by
  unfold pay Whole.raw Whole.mergedFee merged
  refine mul_nonneg (mul_nonneg (by positivity) (prod_nonneg ?_)) (prod_nonneg ?_)
  · intro j _
    unfold bits8;positivity
  intro j _
  exact hn j _
theorem compressed (hn : ∀ j e,0 ≤ W j e) (A : Finset (Whole H)) (ok : ∀ t ∈ A,t.possible w R g) :
    ∑ t ∈ A,pay W (tag8 t) ≤ ∑ k ∈ A.image tag8, (size8 R k:ℚ)*pay W k := by
  have h : ∀ t ∈ A, tag8 t ∈ A.image tag8 := fun t ht => mem_image_of_mem _ ht
  rw [←sum_fiberwise_of_maps_to h]
  apply sum_le_sum
  intro k _
  have p : A.filter (fun t => tag8 t=k) ⊆ pack8 w R k.1 k.2.1 k.2.2 := by
    intro t ht
    obtain ⟨v,e⟩ := mem_filter.mp ht
    rw [←e]
    exact packMem (ok t v)
  have z : (A.filter fun t => tag8 t=k).card ≤ size8 R k :=
    (card_le_card p).trans (bucketCount ..)
  have a : (∑ t ∈ A.filter (fun t => tag8 t=k), pay W (tag8 t)) =
      ∑ _t ∈ A.filter (fun t => tag8 t=k), pay W k := by
    apply sum_congr rfl
    intro t ht
    rw [←(mem_filter.mp ht).2]
  rw [a,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr z) (payNN hn k)
def sumPay (W : H → Bool → ℚ) (g : H → Status) (R : Ranks H) :=
  ∑ k ∈ ledger8 g, (size8 R k:ℚ)*pay W k
theorem endBound (h0 : ∀ j, Input p w (S j) (g j) (W j)) (R : Ranks H) :
    (∑ a ∈ Fintype.piFinset S, finalMean w (p ∘ a) R) ≤ sumPay W g R := by
  obtain ⟨A,ok,h⟩ := finalAverage h0 R
  have hn := fun j => (h0 j).low
  refine h.trans ((compressed hn A (fun t ht => (ok t ht).2)).trans ?_)
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨t,h,rfl⟩ := mem_image.mp hk
    exact tagMem (ok t h).2
  exact fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (payNN hn k)
def meanPay (W : H → Bool → ℚ) (g : H → Status) := avg (sumPay W g)
theorem endMeanBound (h0 : ∀ j, Input p w (S j) (g j) (W j)) :
    (∑ a ∈ Fintype.piFinset S, avg (finalMean w (p ∘ a))) ≤ meanPay W g := by
  simp only [meanPay,avg,←sum_div,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [sum_comm]
  exact sum_le_sum fun R _ => endBound h0 R
theorem payEq (W : H → Bool → ℚ) (g : H → Status) :
    meanPay W g = ∑ k ∈ ledger8 g, factor8 k * pay W k := by
  unfold meanPay sumPay
  rw [sumAvg8]
  apply sum_congr rfl
  intro k _
  rw [avgRight,factorEq8]
#print axioms payEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
