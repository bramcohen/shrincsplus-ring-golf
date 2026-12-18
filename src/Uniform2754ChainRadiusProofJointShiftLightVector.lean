import Uniform2754ChainRadiusProofJointShiftLightTop
import Uniform2754ChainRadiusProofJointShiftLightFree
import Uniform2754ChainRadiusProofJointShiftLightStage
import Alias29FieldOps
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric







open _root_.AgeWords


open Paired.RapidRank

def widenRow (bits value : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => widenRow bits value n + (AgeWords.read 512 n value <<< (bits*n))

theorem widenRowEq (bits value n : ℕ) :
    widenRow bits value n =
      poly n (2^bits) (_root_.Alias29.Radix.unpack (2^512) value) := by
  induction n with
  | zero => simp [widenRow,poly]
  | succ n ih =>
    rw [widenRow,ih,poly,poly,sum_range_succ,natRead,Nat.shiftLeft_eq,pow_mul]

def quickLane (u b k e l : ℕ) (i j h : Bool) (t : Fin 4) (bits : ℕ) :=
  let source := modeClass e l (2^512) (2^14848) (28-e-l) i j h t (kindAt u b)
  widenRow bits (AgeWords.read 14848 k source) (k+e+l+1)

def billVector (C u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (n : ℕ) (h : Bool) (t : Fin 4) (bits : ℕ) :=
  if n ≤ C then
    ∑ e ∈ range (n+1), M (lane q n e) * quickLane u b w.k e (n-e) i j h t bits
  else rawGroup u b q w i j M n h t (2^bits)

theorem billVectorEq (C u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (n : ℕ) (h : Bool) (t : Fin 4) (bits : ℕ)
    (hc : C ≤ 8) (hb : b ≤ 7) (hp : w.k+n ≤ 28) :
    billVector C u b q w i j M n h t bits =
      poly (w.k+n+1) (2^bits) (fun s => slicedBill C u b q w i j M n s h t) := by
  rw [billVector]
  split
  · next hn =>
    simp only [poly,slicedBill,sum_mul]
    rw [sum_comm (s:=range (w.k+n+1))]
    refine sum_congr rfl fun e he => ?_
    have hle := mem_range.mp he
    simp only [quickLane,widenRowEq,natRead,poly,
      show w.k+e+(n-e)+1=w.k+n+1 by omega,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [slicedWord,if_pos (show e+(n-e)≤C by omega),mul_assoc]
  · next hn =>
    rw [rawPoly,poly,poly]
    refine sum_congr rfl fun s hs => ?_
    have hl := mem_range.mp hs
    rw [slicedEq _ _ _ _ _ _ _ _ _ _ _ _ hc hb hp (by omega),if_neg hn]

theorem slicedSmall (C u b k e l s : ℕ) (i j h : Bool) (t : Fin 4) :
    slicedWord C u b k e l s i j h t ≤ 2^768 := by
  unfold slicedWord
  split
  · exact (_root_.Alias29.Radix.unpackLt _ _ _ (by positivity)).le.trans
      (Nat.pow_le_pow_right (by decide) (by decide))
  · exact (_root_.Alias29.Radix.unpackLt _ _ _ (by positivity)).le

theorem billFits (C u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (n s : ℕ) (h : Bool) (t : Fin 4) (hn : n ≤ 28) (hm : ∀ r, M r ≤ 2^590) :
    slicedBill C u b q w i j M n s h t < 2^1363 := by
  refine lt_of_le_of_lt (sum_le_sum (s:=range (n+1)) (fun e _ =>
    Nat.mul_le_mul (hm (lane q n e)) (slicedSmall C u b w.k e (n-e) s i j h t))) ?_
  rw [sum_const,card_range,smul_eq_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (show n+1 ≤ 29 by omega)) (by decide +kernel)

theorem vectorRead (C u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (n s : ℕ) (h : Bool) (t : Fin 4)
    (hc : C ≤ 8) (hb : b ≤ 7) (hp : w.k+n ≤ 28) (hs : s ≤ w.k+n)
    (hm : ∀ r, M r ≤ 2^590) :
    AgeWords.read 1363 s (billVector C u b q w i j M n h t 1363) =
      slicedBill C u b q w i j M n s h t := by
  rw [natRead,billVectorEq _ _ _ _ _ _ _ _ _ _ _ _ hc hb hp]
  exact _root_.Alias29.Radix.extract _ (by positivity) (w.k+n+1)
    (fun x => slicedBill C u b q w i j M n x h t)
    (fun x _ => billFits _ _ _ _ _ _ _ _ _ x _ _ (by omega) hm) _ (by omega)

#print axioms vectorRead
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric







open _root_.AgeWords


open Paired.RapidRank

def vectorCost (C u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F : Paired.Duty.Numeric.Kernel) (n : ℕ) :=
  if w.k+w.x+n ≤ q then
    (den u b)^(q-n) * (16*radix b)^(q-(w.k+n)) *
     ∑ s ∈ range (w.k+n+1), ∑ h : Bool, ∑ t : Fin 4,
       AgeWords.read 1363 s (billVector C u b q w i j M n h t 1363) *
       F h true (Paired.Duty.fullStep w q (w.k+n) s (if s=w.k+n then 0 else t.val))
  else 0

theorem vectorCostEq (C u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F : Paired.Duty.Numeric.Kernel) (n : ℕ) (hc : C ≤ 8) (hb : b ≤ 7) (hq : q ≤ 28)
    (hm : ∀ r, M r ≤ 2^590) :
    vectorCost C u b q w i j M F n = slicedCost C u b q w i j M F n := by
  unfold vectorCost slicedCost
  split
  · apply congrArg ((den u b)^(q-n) * (16*radix b)^(q-(w.k+n)) * ·)
    refine sum_congr rfl fun s hs => sum_congr rfl fun h _ => sum_congr rfl fun t _ => ?_
    have hl := mem_range.mp hs
    rw [vectorRead _ _ _ _ _ _ _ _ _ _ _ _ hc hb (by omega) (by omega) hm]
  · rfl

theorem incomingSmall (q u b : ℕ) (y : Marked) (V : ℕ) (hq : q ≤ 28)
    (hy : y ∈ (allMarked q).image young) (r : ℕ) :
    incoming q u b 14 y V r ≤ 2^590 := by
  have h := ((markedYoung _ _).mp hy).1.1
  unfold Counts.size at h
  have e : slotBits q 14 y ≤ 590 := by unfold slotBits ageLimit;omega
  exact (Nat.mod_lt _ (show (0:ℕ)<2^(slotBits q 14 y) by positivity)).le.trans
    (Nat.pow_le_pow_right (by decide) e)

def vectorStage (C R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11) (V : Marked → ℕ) :=
  let u := Event.width i
  let G := slicedRoll C u q (fun k _ w => WideFinal.invoice C R i q d k false w) (7-(b.val+1))
  ∑ y ∈ (allMarked q).image young, ∑ n ∈ range (q+1),
    vectorCost C u b.val q (Paired.Duty.start y) false false (incoming q u b.val 14 y (V y)) G n

theorem vectorStageEq (C R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11) (V : Marked → ℕ)
    (hc : C ≤ 8) (hb : b.val ≤ 7) (hq : q ≤ 28) :
    vectorStage C R i q d b V = lightStage C R 14 i q d b V := by
  unfold vectorStage lightStage
  dsimp only
  refine sum_congr rfl fun y hy => sum_congr rfl fun n _ => ?_
  exact vectorCostEq _ _ _ _ _ _ _ _ _ _ hc hb hq (incomingSmall _ _ _ _ _ hq hy)
#print axioms vectorStageEq
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
