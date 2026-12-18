import Uniform2754ChainRadiusProofJointBias22
import Alias29ContactsPairThin
import Uniform2754ChainRadiusProofJointTilt22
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

namespace LatePair
namespace Joint
open _root_.Alias29.Radix _root_.RadiusMini.Bias
open Paired.Duty
set_option maxRecDepth 36000
set_option exponentiation.threshold 200000

theorem signs22 : ∀ x : Masks.Mask,
    (∑ m ∈ Paired.Duty.selected 0 false false,orientInt m x * (multiplier m : ℤ)) =
      _root_.RadiusMini.Bias.signed (x 0) (x 1) (x 2) (x 3) := by
  decide +kernel

def scalePack22 (k e : ℕ) (v : Bool)
    (a : FullEvidence 16 7 k (amounts k e) ∅) :=
  ∑ m ∈ Paired.Duty.selected 0 false false,
    Paired.whole 16 7 k (amounts k e) ∅ v m a * multiplier m

theorem packBias22 (k e : ℕ) (v : Bool) (R : ℕ) :
    atPower k e v R =
    _root_.Alias29.Radix.pack R (scalePack22 k e v) (Paired.indexOf 16 7 k (amounts k e) ∅) := by
  let n := amounts k e
  have raw (m : Mask) :
      integralCode 16 7 k n ∅ v m R =
        (_root_.Alias29.Radix.pack R (Paired.whole 16 7 k n ∅ v m) (Paired.indexOf 16 7 k n ∅):ℤ) := by
    have g := (panelInt 16 7 k n ∅ v m R).trans (Paired.powerPanel 16 7 k n ∅ v m R)
    exact_mod_cast g
  have unpacked :
      (_root_.Alias29.Radix.pack R (scalePack22 k e v) (Paired.indexOf 16 7 k n ∅):ℤ) =
        ∑ m ∈ Paired.Duty.selected 0 false false,
          integralCode 16 7 k n ∅ v m R * (multiplier m : ℤ) := by
    simp only [raw,_root_.Alias29.Radix.pack,scalePack22,sum_mul,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => sum_congr rfl fun i _ => ?_
    exact mul_right_comm _ _ _
  have collapse :
      (_root_.Alias29.Radix.pack R (scalePack22 k e v) (Paired.indexOf 16 7 k n ∅):ℤ) =
      ∑ y : Fin (Paths.radix 7), ∑ x : Masks.Mask,
        _root_.RadiusMini.Bias.signed (x 0) (x 1) (x 2) (x 3) * (Paired.codeTerm 16 7 k n ∅ v (Paired.testRank 7 y x) R:ℤ) := by
    rw [unpacked]
    simp only [integralCode,sum_mul,←signs22]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun m _ => ?_
    exact mul_right_comm _ _ _
  unfold _root_.RadiusMini.Bias.atPower
  rw [←Int.toNat_natCast (_root_.Alias29.Radix.pack R _ _),Paired.RapidRank.totalLite,collapse]
  apply congrArg Int.toNat
  symm
  apply Paired.projectBounded 7 (fun t x =>
    _root_.RadiusMini.Bias.signed (x 0) (x 1) (x 2) (x 3) * (Paired.codeTerm 16 7 k n ∅ v t R:ℤ))
  intro t ht
  have eq : masksEquiv ∅ = fun _ => false := by funext i;simp [masksEquiv]
  simp only [Paired.manualEq 16 7 k n v t R ∅ ht,eq,Paired.RapidRank.calcTermEq,
    ←Paired.RapidRank.termLite]
  change _root_.RadiusMini.Bias.orient (t 0) (t 1) (t 2) (t 3) * _ = _
  split
  · rename_i z; rw [z,zero_mul]
  rfl

theorem unitBias22 (k e : ℕ) (v : Bool) (h : populationSize k (amounts k e) = 14) :
    markedPrice22 k (amounts k e) v = _root_.RadiusMini.Bias.one k e v := by
  have hi : 8 < populationSize k (amounts k e) + 1 := by rw [h];decide
  let Z := atPower k e v 1 + 1
  change _ = _root_.Alias29.Radix.unpack Z (atPower k e v Z) 8
  have bound : (∑ s,scalePack22 k e v s) < Z := by
    unfold Z
    rw [packBias22]
    simp [_root_.Alias29.Radix.pack]
  rw [packBias22,_root_.Alias29.Radix.recover _ _ _ _ (Paired.indexBound _ _ _ _ _) bound 8 hi]
  simp only [markedPrice22,Paired.recoverWhole _ _ _ _ _ _ _ _ hi,_root_.Alias29.Radix.atDegree,scalePack22,sum_mul]
  rw [sum_comm]
#print axioms unitBias22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
