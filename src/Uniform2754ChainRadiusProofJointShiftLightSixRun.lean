import Uniform2754ChainRadiusProofJointShiftLightFree
import Uniform2754ChainRadiusProofJointShiftLightCache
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
namespace Later


namespace Six


def upperTotal (u b k e l : ℕ) (i j : Bool) (s : ℕ) (h : Bool) :=
  let f := quickUpper u b k e l s i j h
  f 0 + f 1 + f 2 + f 3

theorem upperTotalEq28 (u b k e l : ℕ) (i j : Bool) (s : ℕ) (h : Bool)
    (hb : b ≤ 7) (hp : k+e+l ≤ 28) (hs : s ≤ k+e+l) :
    (∑ t : Fin 4, upperWord u b k (Paired.lanes e l) i j h t s) = upperTotal u b k e l i j s h := by
  have eq := quickRead u b k e l s hb (by omega) hs i j h
  simp only [upperTotal,eq]
  exact Fin.sum_univ_four _

theorem upperTotalEq (u b k e l : ℕ) (i j : Bool) (s : ℕ) (h : Bool)
    (hb : b ≤ 7) (hp : k+e+l ≤ 6) (hs : s ≤ k+e+l) :
    (∑ t : Fin 4, upperWord u b k (Paired.lanes e l) i j h t s) = upperTotal u b k e l i j s h :=
  upperTotalEq28 u b k e l i j s h hb (by omega) hs

/-- Use the seven-slot registry only inside its certified range. For small
    lane totals with a larger population, sum the four existing mode fields
    directly. Larger lane totals use the broad upper bound as before. -/
def rate (u b k n e : ℕ) (i j : Bool) (s : ℕ) (h : Bool) :=
  if n ≤ 5 then
    if k+n ≤ 6 then cachedLine u b k e (n-e) i j s h
    else
      let f := slicedWord 5 u b k e (n-e) s i j h
      f 0 + f 1 + f 2 + f 3
  else upperTotal u b k e (n-e) i j s h

def lineBill (u b q k : ℕ) (i j : Bool) (M : ℕ → ℕ) (n s : ℕ) (h : Bool) :=
  sumTo (fun e => M (lane q n e) * rate u b k n e i j s h) (n+1)

theorem lineBillLe28 (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (n s : ℕ) (h : Bool) (hb : b ≤ 7) (hp : w.k+n ≤ 28) (hs : s ≤ w.k+n) :
    (∑ t : Fin 4, slicedBill 5 u b q w i j M n s h t) ≤ lineBill u b q w.k i j M n s h := by
  have unfoldBill (t : Fin 4) :=
    slicedEq 5 u b q w i j M n s h t (by decide) hb (by omega) hs
  by_cases hn : n ≤ 5
  · by_cases hk : w.k+n ≤ 6
    · simp only [unfoldBill,if_pos hn,bill,lineBill,rate,if_pos hk,sumTo_eq]
      rw [sum_comm]
      refine sum_le_sum fun e he => ?_
      have hz := mem_range.mp he
      rw [←mul_sum]
      exact Nat.mul_le_mul_left _ (cacheBound u b w.k e (n-e) i j s h (by omega) (by omega))
    · simp only [slicedBill,lineBill,rate,if_pos hn,if_neg hk,sumTo_eq]
      rw [sum_comm]
      refine sum_le_sum fun e _ => ?_
      rw [←mul_sum]
      exact Nat.mul_le_mul_left _ (Fin.sum_univ_four (slicedWord 5 u b w.k e (n-e) s i j h)).le
  simp only [unfoldBill,if_neg hn,broadBill,lineBill,rate,sumTo_eq]
  rw [sum_comm]
  refine sum_le_sum fun e he => ?_
  have hz := mem_range.mp he
  rw [←mul_sum]
  exact Nat.mul_le_mul_left _ (upperTotalEq28 u b w.k e (n-e) i j s h hb (by omega) (by omega)).le

theorem lineBillLe (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (n s : ℕ) (h : Bool) (hb : b ≤ 7) (hp : w.k+n ≤ 6) (hs : s ≤ w.k+n) :
    (∑ t : Fin 4, slicedBill 5 u b q w i j M n s h t) ≤ lineBill u b q w.k i j M n s h :=
  lineBillLe28 u b q w i j M n s h hb (by omega) hs

def directLineCost (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F : CountFee) (n : ℕ) :=
  if w.k+w.x+n ≤ q then
    (den u b)^(q-n) * (16*radix b)^(q-(w.k+n)) *
      sumTo (fun s => lineBill u b q w.k i j M n s true * F true s +
        lineBill u b q w.k i j M n s false * F false s) (w.k+n+1)
  else 0

theorem directLineCostLe28 (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F : CountFee) (n : ℕ) (hb : b ≤ 7) (hq : q ≤ 28) (hm : ∀ r,M r ≤ 2^590) :
    vectorCost 5 u b q w i j M (countState F) n ≤ directLineCost u b q w i j M F n := by
  rw [vectorCostEq 5 u b q w i j M (countState F) n (by decide) hb (by omega) hm]
  unfold slicedCost directLineCost
  split
  · next h =>
    refine Nat.mul_le_mul_left _ ?_
    rw [sumTo_eq]
    refine sum_le_sum fun s hs => ?_
    rw [mem_range] at hs
    have hp : w.k+n ≤ 28 := by omega
    have hx : s ≤ w.k+n := by omega
    have z (a : Bool) := Nat.mul_le_mul_right (F a s) (lineBillLe28 u b q w i j M n s a hb hp hx)
    simp only [countState,Paired.Duty.fullStep,Fintype.sum_bool]
    rw [← sum_mul,← sum_mul]
    with_reducible exact Nat.add_le_add (z true) (z false)
  exact le_rfl

theorem directLineCostLe (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F : CountFee) (n : ℕ) (hb : b ≤ 7) (hq : q ≤ 6) (hm : ∀ r,M r ≤ 2^590) :
    vectorCost 5 u b q w i j M (countState F) n ≤ directLineCost u b q w i j M F n :=
  directLineCostLe28 u b q w i j M F n hb (by omega) hm


def dot (u b k n e : ℕ) (i j : Bool) (F : CountFee) :=
  sumTo (fun s => rate u b k n e i j s true * F true s +
    rate u b k n e i j s false * F false s) (k+n+1)

def lineCost (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F : CountFee) (n : ℕ) :=
  if w.k+w.x+n ≤ q then
    (den u b)^(q-n) * (16*radix b)^(q-(w.k+n)) *
      sumTo (fun e => M (lane q n e) * dot u b w.k n e i j F) (n+1)
  else 0

theorem reorder (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F : CountFee) (n : ℕ) :
    directLineCost u b q w i j M F n = lineCost u b q w i j M F n := by
  unfold directLineCost lineCost
  split
  · apply congrArg ((den u b)^(q-n) * (16*radix b)^(q-(w.k+n)) * ·)
    simp only [lineBill,dot,sumTo_eq,sum_mul,←sum_add_distrib,mul_sum,mul_add,mul_assoc]
    rw [sum_comm]
  rfl

theorem lineCostLe28 (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F : CountFee) (n : ℕ) (hb : b ≤ 7) (hq : q ≤ 28) (hm : ∀ r,M r ≤ 2^590) :
    vectorCost 5 u b q w i j M (countState F) n ≤ lineCost u b q w i j M F n :=
  (directLineCostLe28 u b q w i j M F n hb hq hm).trans_eq (reorder ..)

theorem lineCostLe (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F : CountFee) (n : ℕ) (hb : b ≤ 7) (hq : q ≤ 6) (hm : ∀ r,M r ≤ 2^590) :
    vectorCost 5 u b q w i j M (countState F) n ≤ lineCost u b q w i j M F n :=
  lineCostLe28 u b q w i j M F n hb (by omega) hm

#print axioms reorder
def countRun (u b q : ℕ) (F : CountFee) (h : Bool) (w : Window) :=
  sumTo (lineCost u b q w h true (incomingWord u b q w) F) (q+1)

theorem runUpper28 (u b q : ℕ) (F : CountFee) (h : Bool) (w : Window)
    (hu : u≤64) (hb : b≤7) (hq : q≤28) (hw : valid w q) :
    (∑ n ∈ range (q+1),vectorCost 5 u b q w h true (incomingWord u b q w)
      (countState F) n) ≤ countRun u b q F h w := by
  unfold countRun
  rw [sumTo_eq]
  have hm := small q u b w (by omega) hu hw
  exact sum_le_sum fun n _ => lineCostLe28 _ _ _ _ _ _ _ _ _ hb hq hm

theorem runUpper (u b q : ℕ) (F : CountFee) (h : Bool) (w : Window)
    (hu : u≤64) (hb : b≤7) (hq : q≤6) (hw : valid w q) :
    (∑ n ∈ range (q+1),vectorCost 5 u b q w h true (incomingWord u b q w)
      (countState F) n) ≤ countRun u b q F h w :=
  runUpper28 u b q F h w hu hb (by omega) hw

def TaggedCount (u b q : ℕ) (F G : CountFee) :=
  ∀ (k x y z : Fin (q+1)), k.val+x.val+y.val+z.val ≤ q →
    ∀ (ty tz : Fin 4) (h : Bool), (y.val=0 → ty.val=0) → (z.val=0 → tz.val=0) →
      countRun u b q F h ⟨k,x,y,z,0,ty,tz⟩ ≤ G h k

theorem taggedCountLe28 (u b q : ℕ) (F G : CountFee) (h : Bool) (w : Window)
    (hu : u≤64) (hb : b≤7) (hl : 3≤q) (hq : q≤28) (hw : tagged q w)
    (ok : TaggedCount u b q F G) :
    (∑ n ∈ range (q+1),vectorCost 5 u b q w h true (incomingWord u b q w)
      (countState F) n) ≤ G h w.k := by
  refine (runUpper28 _ _ _ _ _ _ hu hb hq hw.1).trans ?_
  unfold tagged valid at hw
  exact ok ⟨w.k,by omega⟩ ⟨w.x,by omega⟩ ⟨w.y,by omega⟩ ⟨w.z,by omega⟩ hw.1
    ⟨w.ty,by omega⟩ ⟨w.tz,by omega⟩ h hw.2.2.2.2.2.1 hw.2.2.2.2.2.2

theorem taggedCountLe (u b q : ℕ) (F G : CountFee) (h : Bool) (w : Window)
    (hu : u≤64) (hb : b≤7) (hl : 3≤q) (hq : q≤6) (hw : tagged q w)
    (ok : TaggedCount u b q F G) :
    (∑ n ∈ range (q+1),vectorCost 5 u b q w h true (incomingWord u b q w)
      (countState F) n) ≤ G h w.k :=
  taggedCountLe28 u b q F G h w hu hb hl (by omega) hw ok

#print axioms taggedCountLe28
#print axioms taggedCountLe
end Six
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
