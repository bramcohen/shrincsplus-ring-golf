import Uniform2754LateProductRateProject

namespace Uniform2754.LateProduct.Fast
open Alias29.PairLite Alias29.FastRows Alias29.FastEnd
set_option maxHeartbeats 550000
set_option maxRecDepth 12000

theorem top_rates (u e l : ℕ) (i o : Bool) (t : ℕ) :
    rates u 0 e l i o t = rates 64 0 e l i o t := by rfl

theorem middle_rates (u b e l : ℕ) (i o : Bool) (t : ℕ) (lo : 2 ≤ b) (hi : b < 8) :
    rates u b e l i o t = rates 64 2 e l i o t := by
  have capEq : cap b = cap 2 := by
    rw [cap,if_neg (show b ≠ 0 by omega),if_neg (show b ≠ 1 by omega),if_pos hi]
    rfl
  have radEq : radix b = radix 2 := by unfold radix; split_ifs <;> omega
  have lookEq : lookup b = lookup 2 := by
    rw [lookup,if_neg (show b ≠ 0 by omega),if_neg (show b ≠ 1 by omega),if_pos hi]
    rfl
  have startsEq : starts u b = starts 64 2 := by unfold starts; split_ifs <;> omega
  have massEq : fastMass b = fastMass 2 := by
    funext x y z w
    simp only [fastMass,projChunk,projectAll,capEq,lookEq,radEq]
  have cntEq : cnt b = cnt 2 := by
    funext x y z w
    simp only [cnt,chunk,packed,lookEq,radEq]
  have ctrEq : center b = center 2 := by
    funext R x y z w
    simp only [center,capEq,cntEq]
  have termEq : calcTerm u b = calcTerm 64 2 := by
    funext k n v R m x y z w
    simp only [calcTerm,offer0,offer1,offer2,offer3,reserve,startsEq,capEq,radEq,cntEq,ctrEq]
  have gatherEq : gathered u b = gathered 64 2 := by
    funext n v R T L m d
    have freeEq : freeAt u b 0 n v R m = freeAt 64 2 0 n v R m := by
      unfold freeAt
      rw [radEq,termEq,capEq]
    have orientEq : calcOrient b d = calcOrient 2 d := by
      funext x y z w
      unfold calcOrient
      rw [capEq]
    have costEq : totalCost b = totalCost 2 := by
      funext G
      unfold totalCost
      rw [massEq]
    unfold gathered summed
    rw [freeEq,costEq,orientEq,termEq,ctrEq]
  have quotedEq : Raw.quoted u b = Raw.quoted 64 2 := by
    funext n R T L i a c r o t
    simp only [Raw.quoted,gatherEq]
  simp only [rates,Raw.matrix,quotedEq]

private theorem empty_gather (u : ℕ) (n : Bool → ℕ) (v : Bool) (R T L : ℕ)
    (m d : Mask) (hm : m 0 = true) : gathered u 1 n v R T L m d = 0 := by
  have low : 0 < starts u 1 := by unfold starts; split_ifs <;> omega
  have h : freeAt u 1 0 n v R m = 0 := by
    simp only [freeAt,calcTerm,hm,decide_eq_true low,reserve,if_true,Nat.zero_mul,Nat.mul_zero]
  rw [gathered,if_pos h]

private theorem empty_quote (u : ℕ) (n : Bool → ℕ) (R T L : ℕ) (a c r o : Bool) (t : ℕ) :
    Raw.quoted u 1 n R T L true a c r o t = 0 := by
  unfold Raw.quoted
  dsimp only
  simp only [Bool.true_or,if_true]
  split
  · apply empty_gather
    rfl
  rfl

theorem second_zero (u e l : ℕ) (o : Bool) (t : ℕ) :
    rates u 1 e l true o t = (1,0) := by
  have h (R T L : ℕ) : Raw.matrix u 1 e l R T L true o t = 0 := by
    simp only [Raw.matrix,empty_quote,Nat.zero_add]
  simp only [rates,h,Nat.zero_add]

#print axioms middle_rates
#print axioms second_zero
end Uniform2754.LateProduct.Fast
