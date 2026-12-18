import Alias29PinFlexExpand
import Alias29PinFlexSurface
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

theorem reward (W : H → Bool → ℚ) (g : H → Status) (d : ℕ) (f v : Run → ℚ) :
    reward8 d (∏ j,matrix8 (g j).live (W j) f v) =
    ∑ s ∈ (others g).powerset,weight W g s * basis8 d (centers g).card s.card f v := by
  simp only [linear8]
  change reward8 d (∏ j,piece (W j) (g j).live (centralSeries8 f v) (fresh8 f v)) = _
  simp only [expand,map_sum,rewardScale8,basis8]
def amount (W : H → Bool → ℚ) (g : H → Status) (T : ℕ → ℕ → ℚ) :=
  ∑ s ∈ (others g).powerset,weight W g s * T (centers g).card s.card
theorem compute (W : H → Bool → ℚ) (g : H → Status) :
    meanPay W g = amount W g table8 := by
  rw [surfaceEq8]
  simp only [surface8,reward,sumAvg8,avgTimes,←mixEq8,component8,amount,table8,mul_sum]
  conv_lhs =>
    arg 2;ext m
    rw [sum_comm]
  rw [sum_comm]
theorem finalCost (h0 : ∀ j, Input p w (S j) (g j) (W j)) (T : ℕ → ℕ → ℚ)
    (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h) :
    (∑ a ∈ Fintype.piFinset S,avg (finalMean w (p ∘ a))) ≤ amount W g T := by
  refine (endMeanBound h0).trans ?_
  rw [compute,amount,amount]
  apply sum_le_sum
  intro s hs
  apply mul_le_mul_of_nonneg_left
  · apply cap
    have ha : (centers g).card+(others g).card=Fintype.card H := by
      rw [centers,others,card_filter_add_card_filter_not,card_univ]
    exact (Nat.add_le_add_left (card_le_card (mem_powerset.mp hs)) _).trans ha.le
  unfold weight
  exact mul_nonneg (mul_nonneg (prod_nonneg fun j _ => (h0 j).low _)
    (prod_nonneg fun j _ => (h0 j).low _)) (prod_nonneg fun j _ => (h0 j).low _)
#print axioms finalCost

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
