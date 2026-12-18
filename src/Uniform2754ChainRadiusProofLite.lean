import Uniform2754ChainRadiusProofOne
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace RankPacking
open _root_.Alias29.Radix
open _root_.Alias29.CDF

theorem rootLinear (u R : ℕ) (a : Target) (x : Masks.Mask) :
    let L := rankFactors u a x 1 0 0
    Assignment.coeff L 0 + (R:ℚ)*Assignment.coeff L 1 =
      (codeTerm 0 8 1 (fun _ => 0) ∅ true (testRank 8 a x) R:ℚ) * (4096 / (16*rankDen:ℚ)) := by
  have ht := testBound 8 a x
  have e : codeTerm 0 8 1 (fun _ => 0) ∅ true (testRank 8 a x) R =
      centerDigits 8 (testRank 8 a x) R * 16 := by
    rw [manualEq _ _ _ _ _ _ _ _ ht]
    simp [manualTerm,masksEquiv,roleCount,ask]
  have line (p : ℕ × ℕ) :
      Assignment.coeff [scaled rankDen p] 0 + (R:ℚ)*Assignment.coeff [scaled rankDen p] 1 =
        (polynomial R p : ℚ)/rankDen := by
    simp [Assignment.coeff,scaled,polynomial]
    ring
  dsimp only
  rw [raw_eq,raw]
  simp only [Nat.sub_zero,List.replicate_zero,List.append_nil,List.replicate_one,List.map_cons,List.map_nil,
    raw_grid,line,rootGrid _ _ ht,e,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem rootEq (u R : ℕ) (v : Mask) :
    rankPrice u v 1 0 0 0 + (R:ℚ)*rankPrice u v 1 0 0 1 =
      (_root_.Alias29.PairLite.calcSum 0 8 1 (fun _ => 0) true R (masksEquiv ∅) (masksEquiv v) : ℚ) *
        (4096 / (16*rankDen:ℚ)) / Fintype.card Target := by
  rw [RapidRank.sumLite,←rankEvalEq]
  rw [rankPriceExact,rankPriceExact,avg,avg,←mul_div_assoc,←add_div]
  apply congrArg (fun z : ℚ => z / Fintype.card Target)
  simp only [integralCode,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    intEq,mul_sum,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  refine sum_congr rfl fun x _ => ?_
  rw [mul_left_comm (R:ℚ),←mul_add]
  have h := rootLinear u R a x
  dsimp only at h
  rw [h,mul_assoc]
#print axioms rootEq
end RankPacking
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
