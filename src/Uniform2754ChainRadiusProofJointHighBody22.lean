import Uniform2754ChainRadiusProofJointFrontAllProof22
import Uniform2754ChainRadiusProofJointHighJet22
import Uniform2754ChainRadiusProofJointExpandedTicket22
import Uniform2754ChainRadiusProofJointHighRearProof22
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
open Bands.Cohorts.ChainRim.Adjusted.Tight MenuDP MenuDP.BatchMenu.Scalar.Direct
open _root_.RadiusMini.Trial _root_.RadiusMini.Extended
set_option maxHeartbeats 12000000
set_option maxRecDepth 44000
set_option exponentiation.threshold 1500000

theorem allFrontPrice (big : Bool) (count x h : ℕ) (hx : x ≤ 22) (hh : h ≤ x) :
    initialRows 22 0 count ({0} : Mask) big x 0 h = _root_.RadiusMini.High.front x h := by
  cases big
  · exact Pilot22Small.everyRow _ _ _ hx hh
  exact Pilot22Big.everyRow _ _ _ hx hh

def entirePlan (m : Fin 16) (p D j a : ℕ) :=
  _root_.RadiusMini.Trial.add D fun x => _root_.RadiusMini.Trial.add x fun h =>
    _root_.RadiusMini.Trial.add h fun r =>
      let e := D-x+a+r
      let k := j-(h-r)
      if h-r ≤ j ∧ k ≤ e then
        _root_.RadiusMini.High.leftCost D a x h r *
          _root_.RadiusMini.High.finalRow m p x e a k
      else 0

def entireComponent (m : Fin 16) (p D j a x h r : ℕ) (B : Region) :=
  let e := D-x+a+r
  let i := j-(h-r)
  if r ≤ h ∧ x ≤ D ∧ h-r ≤ j ∧ i ≤ e then
    (raiseTicket 22 x (_root_.RadiusMini.High.front x h) * leftWeight B r x h) *
    (raiseTicket 22 e (finalRows 22 (lateClass (Bands.Cohorts.ChainRim.masked m) (laneLimit 22 p)) (Bands.Cohorts.ChainRim.masked m) B.high e a i) * rightWeight B a r e i)
  else 0


def territory (x e : ℕ) : Region := if 12<x then .early else if 12<e then .late else .short

theorem regionPrice (m : Fin 16) (p x e a j : ℕ) (he : e ≤ 22) (ha : a ≤ e) (hj : j ≤ e) :
    finalRows 22 (lateClass (Bands.Cohorts.ChainRim.masked m) (laneLimit 22 p))
      (Bands.Cohorts.ChainRim.masked m) (territory x e).high e a j =
        _root_.RadiusMini.High.finalRow m p x e a j := by
  unfold _root_.RadiusMini.High.finalRow
  split
  · rename_i h
    rw [territory,if_pos h.1]
    exact extraRear m p e a j h.2 ha hj
  rename_i h
  have eq : (territory x e).high = decide (12<e) := by
    unfold territory;split_ifs <;> simp [Region.high] <;> omega
  rw [eq,actualRear m p e a j he ha hj]

theorem entireStep (m : Fin 16) (p D j a x h r : ℕ)
    (hD : D ≤ 22) (ha : D+a ≤ 22) (hx : x ≤ D) (hh : h ≤ x) (hr : r ≤ h) :
    (∑ B ∈ ([.short,.early,.late] : List Region).toFinset, entireComponent m p D j a x h r B) =
      let e := D-x+a+r
      let i := j-(h-r)
      if h-r ≤ j ∧ i ≤ e then _root_.RadiusMini.High.leftCost D a x h r *
        _root_.RadiusMini.High.finalRow m p x e a i else 0 := by
  let e := D-x+a+r
  let i := j-(h-r)
  have B : ∀ r : Region, r ∈ ([.short,.early,.late] : List Region).toFinset := by
    intro z;cases z <;> decide
  rw [sum_eq_single_of_mem _ (B (territory x e))]
  · have pad : 1024*precision = 2^42 := by decide
    have exp : 44-(x+e) = (22-x)+(22-e) := by omega
    have lft : leftWeight (territory x e) r x h = h.choose r := by
      unfold territory;split_ifs <;> simp [leftWeight,Region.left,show r≤x by omega, *] <;> omega
    have rgt : rightWeight (territory x e) a r e i = (e-a).descFactorial r := by
      unfold territory;split_ifs <;> simp [rightWeight,Region.right,show a+r≤e by omega, *] <;> omega
    unfold entireComponent
    dsimp only
    simp only [hr,hx,true_and]
    split
    · change (raiseTicket 22 x (_root_.RadiusMini.High.front x h) * leftWeight (territory x e) r x h) *
        (raiseTicket 22 e (finalRows 22 (lateClass (Bands.Cohorts.ChainRim.masked m) (laneLimit 22 p)) (Bands.Cohorts.ChainRim.masked m) (territory x e).high e a i) * rightWeight (territory x e) a r e i) = _
      unfold _root_.RadiusMini.High.leftCost
      rw [lft,rgt,regionPrice _ _ _ _ _ _ (by omega) (by omega) (by omega),chooseEq]
      simp only [raiseTicket,pad,downEq]
      have ex : 44-(x+(D-x+a+r)) = (22-x)+(22-e) := exp
      rw [ex,pow_add]
      unfold i e
      ring
    rfl
  intro z _ ne
  unfold territory e at ne
  by_cases h1 : 12 < x
  · cases z <;> simp [entireComponent,leftWeight,rightWeight,Region.left,Region.right,h1] at ne ⊢
  by_cases h2 : 12 < D-x+a+r
  · cases z <;> simp [entireComponent,leftWeight,rightWeight,Region.left,Region.right,h1,h2] at ne ⊢
  cases z <;> simp [entireComponent,leftWeight,rightWeight,Region.left,Region.right,h1,h2] at ne ⊢

theorem entireTicket (m : Fin 16) (p D j a : ℕ) (hD : D ≤ 22) (ha : D+a ≤ 22) :
    integerGroup 22 0 8 (laneLimit 22 p) {0} (Bands.Cohorts.ChainRim.masked m) D j a = entirePlan m p D j a := by
  simp only [integerGroup,sparseCell,loopEq]
  refine Eq.trans (b:=∑ B ∈ ([.short,.early,.late] : List Region).toFinset, ∑ r ∈ range 23,
    ∑ x ∈ range 23, ∑ h ∈ range (x+1), entireComponent m p D j a x h r B) ?_ ?_
  · refine sum_congr rfl fun B _ => sum_congr rfl fun r _ => sum_congr rfl fun x hx => sum_congr rfl fun h hh => ?_
    rw [mem_range] at hx hh
    unfold entireComponent
    rw [allFrontPrice _ _ _ _ (by omega) (by omega)]
  simp only [entirePlan,_root_.RadiusMini.Trial.add,←listSums]
  conv_lhs =>
    arg 2; ext B
    rw [sum_comm]
  rw [sum_comm]
  refine Eq.trans (sum_subset (range_mono (show D+1 ≤ 23 by omega)) ?_).symm ?_
  · intro x _ hx
    rw [mem_range] at hx
    simp [entireComponent,show ¬x≤D by omega]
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
    simp [entireComponent,show ¬r≤h by omega]
  exact sum_congr rfl fun r hr => entireStep m p D j a x h r hD ha
    (by omega) (by omega) (by rw [mem_range] at hr;omega)


#print axioms entireTicket
end Joint.Long
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
