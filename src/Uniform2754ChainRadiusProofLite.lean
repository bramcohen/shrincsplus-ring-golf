import Uniform2754ChainRadiusProofCDF
import Alias29ContactsPairRankLiteEq
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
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
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
theorem rootGrid (t : _root_.Alias29.CDF.Quad) (R : ℕ) (ht : ∀ i,t i ≤ Paths.cap 8 + 1) :
    polynomial R (gridPair .centered False False t) = 4096 * centerDigits 8 t R := by
  rw [←centerDigitsEq 8 t R 0 false ht]
  have menu : Paired.menu .centered 0 8 =
      [.initial 0,.initial 1,.initial 2,.initial 3,.initial 4] := rfl
  have g (j : ℕ) : Cohorts.gate .centered False False (.initial j) := by
    simp [Cohorts.gate,Status.live]
  have e (j : ℕ) : fromGrid .centered False False t (.initial j) =
      4096 * ((Run.initial j).atom 1).copies * oneCount 8 (.plain (.initial j)) t := by
    rw [fromGrid,if_pos (g j),copies]
    rfl
  simp only [gridPair,polynomial,booth,Paired.offers,menu,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,List.toFinset_cons,List.toFinset_nil]
  simp [e,sliceNum,rawNum,Paired.band,Status.live,Choice.shape,Choice.radius,
    Run.wide,Cohorts.still,Run.atSlot,Event.live,stayNum]
  ring

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 31000 in
set_option exponentiation.threshold 300000 in
theorem rawZero :
    _root_.Alias29.PairLite.calcSum 0 8 1 (fun _ => 0) true 0 (fun _ => false) (fun _ => false)
      = 5496032 := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 31000 in
set_option exponentiation.threshold 300000 in
theorem rawOne :
    _root_.Alias29.PairLite.calcSum 0 8 1 (fun _ => 0) true 1 (fun _ => false) (fun _ => false)
      = 5705552 := by decide +kernel

#print axioms rawZero
#print axioms rootGrid
end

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
