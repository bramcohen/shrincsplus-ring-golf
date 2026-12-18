import Uniform2754ChainRadiusProofJointRearProof22
import Uniform2754ChainRadiusProofJointHalf22
import Uniform2754ChainRadiusProofJointFactor22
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

namespace Joint.Long
open Bands.Cohorts.ChainRim.Adjusted.Tight MenuDP
open _root_.RadiusMini.Trial _root_.RadiusMini.Extended
set_option maxHeartbeats 9000000
set_option maxRecDepth 44000
set_option exponentiation.threshold 1500000

def projected (m : Fin 16) (p D j a : ℕ) :=
  _root_.RadiusMini.Trial.add D fun x => _root_.RadiusMini.Trial.add x fun h =>
    _root_.RadiusMini.Trial.add h fun r =>
      let e := D-x+a+r
      let k := j-(h-r)
      if h-r ≤ j ∧ k ≤ e then
        _root_.RadiusMini.Trial.first x h * (mulDown h r / mulDown r r) *
        _root_.RadiusMini.Extended.rear m p e a k * mulDown (e-a) r * (2^42)^(44-(x+e))
      else 0

def expandedFold (m : Fin 16) (p D j a : ℕ) :=
  _root_.RadiusMini.Trial.add D fun y => _root_.RadiusMini.Trial.add y fun z =>
    let e := D-y+a
    let k := j-z
    if z ≤ j ∧ k ≤ e then
      frontSum D y z * (WarmMini.via e fun w => WarmMini.via k (_root_.RadiusMini.Extended.rear m p w a)) *
        (2^42)^(44-(D+e))
    else 0

def component (m : Fin 16) (p D j a x h r : ℕ) (B : Region) :=
  let e := D-x+a+r
  let i := j-(h-r)
  if r ≤ h ∧ x ≤ D ∧ h-r ≤ j ∧ i ≤ e then
    (raiseTicket 22 x (front22 x h) * leftWeight B r x h) *
    (raiseTicket 22 e (finalRows 22 (lateClass (Bands.Cohorts.ChainRim.masked m) (laneLimit 22 p)) (Bands.Cohorts.ChainRim.masked m) B.high e a i) * rightWeight B a r e i)
  else 0

theorem componentEq (m : Fin 16) (p D j a x h r : ℕ)
    (hD : D ≤ 8) (ha : D+a ≤ 22) (hx : x ≤ D) (hh : h ≤ x) (hr : r ≤ h) :
    (∑ B ∈ ([.short,.early,.late] : List Region).toFinset, component m p D j a x h r B) =
      let e := D-x+a+r
      let i := j-(h-r)
      if h-r ≤ j ∧ i ≤ e then
        _root_.RadiusMini.Trial.first x h * (mulDown h r / mulDown r r) *
        _root_.RadiusMini.Extended.rear m p e a i * mulDown (e-a) r * (2^42)^(44-(x+e))
      else 0 := by
  let e := D-x+a+r
  let i := j-(h-r)
  have B : ∀ r : Region, r ∈ ([.short,.early,.late] : List Region).toFinset := by
    intro z;cases z <;> decide
  have eq : (∑ z ∈ ([.short,.early,.late] : List Region).toFinset, component m p D j a x h r z)
      = component m p D j a x h r (if 12 < e then .late else .short) := by
    rw [sum_eq_single_of_mem _ (B (if 12<e then .late else .short))]
    intro z _ ne
    by_cases high : 12 < e
    · have he : ¬ D-x+a+r ≤ 12 := by omega
      cases z <;> simp [high,component,leftWeight,rightWeight,Region.left,Region.right,
        show ¬12<x by omega,he] at ne ⊢
    have he : ¬12 < D-x+a+r := by omega
    cases z <;> simp [high,component,leftWeight,rightWeight,Region.left,Region.right,
      show ¬12<x by omega,he] at ne ⊢
  have small : x ≤ 8 := by omega
  have pad : 1024*precision = 2^42 := by decide
  have exp : 44-(x+e) = (22-x)+(22-e) := by omega
  let z : Region := if 12<e then .late else .short
  have lft : leftWeight z r x h = h.choose r := by
    unfold z;split <;> simp [leftWeight,Region.left,show x≤12 by omega,show r≤x by omega]
  have rgt : rightWeight z a r e i = (e-a).descFactorial r := by
    unfold z
    split
    · rename_i h';simp [rightWeight,Region.right,h',show a+r≤e by omega]
    simp [rightWeight,Region.right,show e≤12 by omega,show a+r≤e by omega]
  have high : z.high = decide (12<e) := by by_cases t : 12 < e <;> simp [z,t,Region.high]
  rw [eq]
  unfold component
  dsimp only
  simp only [hr,hx,true_and]
  split
  · change (raiseTicket 22 x (front22 x h) * leftWeight z r x h) *
      (raiseTicket 22 e (finalRows 22 (lateClass (Bands.Cohorts.ChainRim.masked m) (laneLimit 22 p)) (Bands.Cohorts.ChainRim.masked m) z.high e a i) * rightWeight z a r e i) = _
    rw [lft,rgt,high,actualRear _ _ _ _ _ (by omega) (by omega) (by omega),chooseEq,downEq,firstEq22 _ _ small hh]
    simp only [raiseTicket,pad]
    change _ = _ * (2^42)^(44-(x+e))
    rw [exp,pow_add]
    unfold i e
    ring
  rfl

#print axioms componentEq

open Bands.Cohorts.ChainRim.Adjusted.Tight

theorem ticketEq (m : Fin 16) (p D j a : ℕ) (hD : D ≤ 8) (ha : D+a ≤ 22) :
    integerGroup 22 0 8 (laneLimit 22 p) {0} (Bands.Cohorts.ChainRim.masked m) D j a = projected m p D j a := by
  rw [groupRead22 _ _ _ _ _ hD]
  simp only [fastGroup22,sparseCell,loopEq]
  change (∑ B ∈ ([.short,.early,.late] : List Region).toFinset, ∑ r ∈ range 23,
    ∑ x ∈ range 23, ∑ h ∈ range (x+1), component m p D j a x h r B) =
      _
  simp only [projected,_root_.RadiusMini.Trial.add,←listSums]
  conv_lhs =>
    arg 2; ext B
    rw [sum_comm]
  rw [sum_comm]
  refine Eq.trans (sum_subset (range_mono (show D+1 ≤ 23 by omega)) ?_).symm ?_
  · intro x _ hx
    rw [mem_range] at hx
    simp [component,show ¬x≤D by omega]
  refine sum_congr rfl fun x hx => ?_
  rw [mem_range] at hx
  conv_lhs =>
    arg 2; ext B
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun h hh => ?_
  rw [mem_range] at hh
  rw [sum_comm]
  refine Eq.trans (sum_subset (range_mono (show h+1 ≤ 23 by omega)) ?_).symm ?_
  · intro r _ hr
    rw [mem_range] at hr
    simp [component,show ¬r≤h by omega]
  exact sum_congr rfl fun r hr => componentEq m p D j a x h r hD ha
    (by omega) (by omega) (by rw [mem_range] at hr;omega)

theorem foldedEq (m : Fin 16) (p D j a : ℕ) (hd : D≤8) (ha : D+a≤22) :
    projected m p D j a = expandedFold m p D j a := by
  simp only [projected,expandedFold,_root_.RadiusMini.Trial.frontSum,_root_.RadiusMini.Trial.add,←listSums,viaEq]
  rw [diagonal22]
  refine sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_
  rw [mem_range] at hy hz
  split
  · rename_i h
    simp only [sum_mul]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    have E : D-(y+r)+a+r = D-y+a := by omega
    have ex : 44-(y+r+(D-y+a)) = D-y-r + (44-(D+(D-y+a))) := by omega
    simp only [E,Nat.add_sub_cancel,if_pos h,ex,pow_add]
    ring
  rename_i h
  exact sum_eq_zero fun r hr => by
    rw [mem_range] at hr
    have E : D-(y+r)+a+r = D-y+a := by omega
    simp only [E,Nat.add_sub_cancel,if_neg h]

theorem halfReverse (B p D a : ℕ) (m : Fin 16) :
    reverseTable (D+a) (fun j => expandedFold m p D j a) B =
      _root_.RadiusMini.Extended.jet B p D a m := by
  simp only [reverseTable,expandedFold,_root_.RadiusMini.Extended.jet,revFront,revRear,
    _root_.RadiusMini.Trial.add,←listSums,viaEq,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [mem_range] at hy
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  rw [mem_range] at hz
  let e := D-y+a
  let f := fun i => frontSum D y z * _root_.RadiusMini.Extended.rear m p e a i * (2^42)^(44-(D+e))
  refine (zipper B (D+a) e z f (by unfold e;omega)).trans ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  have eq : D+a-(k+z)=y-z+(e-k) := by unfold e;omega
  rw [eq,pow_add]
  unfold f e
  ring

theorem paidReverse (B p D a : ℕ) (m : Fin 16) (hd : D ≤ 8) (ha : D+a ≤ 22) :
    reverseTable (D+a) (fun j => integerGroup 22 0 8 (laneLimit 22 p) {0}
      (Bands.Cohorts.ChainRim.masked m) D j a) B =
      _root_.RadiusMini.Extended.jet B p D a m := by
  simp_rw [Long.ticketEq m p D _ a hd ha,Long.foldedEq m p D _ a hd ha]
  exact Long.halfReverse _ _ _ _ _
theorem expandedReverse (B p D a : ℕ) (m : Fin 16) (hd : D ≤ 8) (ha : a ≤ 14) :
    reverseTable (D+a) (fun j => integerGroup 22 0 8 (laneLimit 22 p) {0}
      (Bands.Cohorts.ChainRim.masked m) D j a) B =
      _root_.RadiusMini.Extended.jet B p D a m :=
  paidReverse B p D a m hd (by omega)

theorem firstCut (n b b' : ℕ) (l : Mask) (big : Bool) :
    initialRows n 0 b l big = initialRows n 0 b' l big := by
  unfold initialRows
  simp

theorem anyCount (n b b' lim : ℕ) (l v : Mask) (D j a : ℕ) :
    integerGroup n 0 b lim l v D j a = integerGroup n 0 b' lim l v D j a := by
  unfold integerGroup
  simp_rw [firstCut n (n-b) (n-b')]

theorem freeReverse (B b p D a : ℕ) (m : Fin 16) (hd : D ≤ 8) (ha : D+a ≤ 22) :
    reverseTable (D+a) (fun j => integerGroup 22 0 b (laneLimit 22 p) {0}
      (Bands.Cohorts.ChainRim.masked m) D j a) B =
      _root_.RadiusMini.Extended.jet B p D a m := by
  simp_rw [anyCount 22 b 8]
  exact paidReverse B p D a m hd ha
#print axioms freeReverse
end Joint.Long
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

