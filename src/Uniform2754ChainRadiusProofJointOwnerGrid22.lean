import Uniform2754ChainRadiusProofJointMixedProof22
import Uniform2754ChainRadiusProofJointHighSample22
import Uniform2754ChainRadiusProofJointFrontAllProof22
import Uniform2754ChainRadiusProofJointHighJet22
import Uniform2754ChainRadiusProofJointExpandedTicket22
import Uniform2754ChainRadiusProofJointHighRear22
import Uniform2754ChainRadiusProofJointRearProof22
import Uniform2754ChainRadiusProofJointHighScaleProof22
import Uniform2754ChainRadiusProofJointMixedFlow22
import Uniform2754ChainRadiusProofJointOwner22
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
section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
namespace Long
open MenuDP MenuDP.BatchMenu MenuDP.BatchMenu.Scalar MenuDP.BatchMenu.Scalar.Direct.Variable
open _root_.RadiusMini.Extended
set_option maxHeartbeats 12000000
set_option maxRecDepth 43000
set_option exponentiation.threshold 1500000

theorem highSingle2 (B n t : ℕ) (hn : n ≤ 22) :
    BatchMenu.back 22 22 (clipped t) ({2} : Mask) (true) n B =
      _root_.RadiusMini.Extended.highSingle 2 (clipped t) B n := by
  let big := true
  have h : Draws.ceiling (ceilingDepth 2) Card22x2.pile = 508 := by decide +kernel
  have k : floorDue 22 (Ordinary2754.cap 22) 2 (clipped t) =
      _root_.RadiusMini.Extended.order 2 (clipped t) := by
    have he : clipped (clipped t) = clipped t := by unfold clipped;split_ifs <;> omega
    have a := floor2 ⟨clipped t,by unfold clipped;split_ifs <;> omega⟩
    dsimp only at a
    rwa [he] at a
  have eq (A : Finset Wide.Ticket) :
      latePass 22 22 big A = BatchMenu.transfer 22 (Card22x2.payAt big false A) := by
    simp only [latePass,Card22x2.payAt,Bool.false_eq_true,if_false]
    split
    · rfl
    funext x i R;cases i <;> simp [BatchMenu.transfer]
  simp [BatchMenu.back,Wide.History2754.firstLoss]
  change programWord (Card22x2.shape big) (fun i => latePass 22 22 big (Card22x2.offer i))
    BatchMenu.one 521 (Draws.ceiling (ceilingDepth 2) Card22x2.pile)
    (floorDue 22 (Ordinary2754.cap 22) 2 (clipped t)) n B = _
  simp only [h,k,eq,←tableEq]
  exact Card22x2.valid508 22 B big false 521 _ n (by omega)

theorem highSingle3 (B n t : ℕ) (hn : n ≤ 22) :
    BatchMenu.back 22 22 (clipped t) ({3} : Mask) (true) n B =
      _root_.RadiusMini.Extended.highSingle 3 (clipped t) B n := by
  let big := true
  have h : Draws.ceiling (ceilingDepth 3) Card22x3.pile = 508 := by decide +kernel
  have k : floorDue 22 (Ordinary2754.cap 22) 3 (clipped t) =
      _root_.RadiusMini.Extended.order 3 (clipped t) := by
    have he : clipped (clipped t) = clipped t := by unfold clipped;split_ifs <;> omega
    have a := floor3 ⟨clipped t,by unfold clipped;split_ifs <;> omega⟩
    dsimp only at a
    rwa [he] at a
  have eq (A : Finset Wide.Ticket) :
      latePass 22 22 big A = BatchMenu.transfer 22 (Card22x3.payAt big false A) := by
    simp only [latePass,Card22x3.payAt,Bool.false_eq_true,if_false]
    split
    · rfl
    funext x i R;cases i <;> simp [BatchMenu.transfer]
  simp [BatchMenu.back,Wide.History2754.firstLoss]
  change programWord (Card22x3.shape big) (fun i => latePass 22 22 big (Card22x3.offer i))
    BatchMenu.one 521 (Draws.ceiling (ceilingDepth 3) Card22x3.pile)
    (floorDue 22 (Ordinary2754.cap 22) 3 (clipped t)) n B = _
  simp only [h,k,eq,←tableEq]
  exact Card22x3.valid508 22 B big false 521 _ n (by omega)

open Bands.Cohorts.ChainRim.Adjusted.Tight _root_.RadiusMini.Extended _root_.RadiusMini.Trial _root_.Uniform2754.Small.Packed
theorem largeRead2 (t e a j : ℕ) (he : e ≤ 12) (ha : a ≤ e) (hj : j ≤ e) :
    finalRows 22 (clipped t) ({2} : Mask) (true) e a j =
      limb (2^1440) ((highSide2 (clipped t))[e]?.getD 0) (a*23+j) := by
  obtain ⟨fit,value⟩ := highOK2 _ (ofSide t) ⟨e,by omega⟩
  have small : BatchMenu.back 22 22 (clipped t) ({2} : Mask) (true) e 1 <
      BatchMenu.radix 22 := by
    rw [highSingle2 _ _ _ (by omega)]
    exact fit
  have read := (BatchMenu.read (backOk 22 22 (clipped t) ({2} : Mask) (true))
    _ e a j (by omega) (by omega) (by omega) small).symm
  rw [read,highSingle2 _ _ _ (by omega)]
  change _root_.RadiusMini.Extended.highSingle 2 (clipped t) (2^1440) e = _ at value
  rw [←value]
  rfl

theorem largeRead3 (t e a j : ℕ) (he : e ≤ 12) (ha : a ≤ e) (hj : j ≤ e) :
    finalRows 22 (clipped t) ({3} : Mask) (true) e a j =
      limb (2^1440) ((highSide3 (clipped t))[e]?.getD 0) (a*23+j) := by
  obtain ⟨fit,value⟩ := highOK3 _ (ofSide t) ⟨e,by omega⟩
  have small : BatchMenu.back 22 22 (clipped t) ({3} : Mask) (true) e 1 <
      BatchMenu.radix 22 := by
    rw [highSingle3 _ _ _ (by omega)]
    exact fit
  have read := (BatchMenu.read (backOk 22 22 (clipped t) ({3} : Mask) (true))
    _ e a j (by omega) (by omega) (by omega) small).symm
  rw [read,highSingle3 _ _ _ (by omega)]
  change _root_.RadiusMini.Extended.highSingle 3 (clipped t) (2^1440) e = _ at value
  rw [←value]
  rfl

theorem extraRear (m : Fin 16) (p e a j : ℕ) (he : e ≤ 12) (ha : a ≤ e) (hj : j ≤ e) :
    finalRows 22 (lateClass (Bands.Cohorts.ChainRim.masked m) (laneLimit 22 p))
      (Bands.Cohorts.ChainRim.masked m) (true) e a j =
        _root_.RadiusMini.Extended.additional m p e a j := by
  unfold _root_.RadiusMini.Extended.additional
  split
  · rename_i h;subst m
    have mv : Bands.Cohorts.ChainRim.masked 4 = ({2} : Mask) := by decide +kernel
    rw [lateClass,if_pos (show PackedRow.isolated (Bands.Cohorts.ChainRim.masked 4)
        from ⟨2,by decide,mv⟩),clippedEq,mv]
    exact largeRead2 _ _ _ _ he ha hj
  rename_i h4
  split
  · rename_i h;subst m
    have mv : Bands.Cohorts.ChainRim.masked 8 = ({3} : Mask) := by decide +kernel
    rw [lateClass,if_pos (show PackedRow.isolated (Bands.Cohorts.ChainRim.masked 8)
        from ⟨3,by decide,mv⟩),clippedEq,mv]
    exact largeRead3 _ _ _ _ he ha hj
  rename_i h8
  rw [Long.ordinaryPrice22 h4 h8 _ _ _ _ _ rfl (by omega) (by omega) (by omega)]
  have eq := highNormal m h4 h8 ⟨e,by omega⟩
  dsimp only at eq
  rw [eq]
  rfl
#print axioms extraRear
end Long
end Joint
end LatePair
end Duty
end

section
section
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

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
namespace Long
open _root_.Uniform2754.Small.Packed Polynomial
open _root_.RadiusMini.Trial _root_.RadiusMini.High
open Bands.Cohorts.ChainRim.Adjusted.Tight MenuDP
set_option maxHeartbeats 6500000
set_option maxRecDepth 44000
set_option exponentiation.threshold 1500000

theorem wholeReverse (B b p D a : ℕ) (m : Fin 16) (ha : D+a ≤ 22) :
    reverseTable (D+a) (fun j => integerGroup 22 0 b (laneLimit 22 p) {0}
      (Bands.Cohorts.ChainRim.masked m) D j a) B =
      _root_.RadiusMini.High.smart B p D a m := by
  unfold _root_.RadiusMini.High.smart
  split
  · exact freeReverse B b p D a m (by omega) ha
  simp_rw [anyCount 22 b 8,entireTicket m p D _ a (by omega) ha]
  simp only [reverseTable,entirePlan,_root_.RadiusMini.High.kernel,_root_.RadiusMini.High.reverse,
    _root_.RadiusMini.Trial.add,←listSums,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [mem_range] at hx
  rw [sum_comm]
  refine sum_congr rfl fun h hh => ?_
  rw [mem_range] at hh
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hr
  let e := D-x+a+r
  let f := fun i => _root_.RadiusMini.High.leftCost D a x h r *
    _root_.RadiusMini.High.finalRow m p x e a i
  refine (zipper B (D+a) e (h-r) f (by unfold e;omega)).trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  have eq : D+a-(k+(h-r))=x-h+(e-k) := by unfold e;omega
  rw [eq,pow_add]
  unfold f e
  ring

theorem globalCombine (B b s p D A t k y : ℕ) (hs : s+b ≤ 22)
    (ht : t ≤ p) (hk : k ≤ D) (hot : t+k ≤ A) (cold : A+(p-t)+(D-k) ≤ b) :
    _root_.RadiusMini.High.together B b s p D y (A-t-k) =
    ∑ m : Fin 16, hotPacked 22 b s p D A t k y 0 {0} m B := by
  unfold _root_.RadiusMini.High.together _root_.RadiusMini.High.root
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange,sum_mul,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  have ex : b-A-(p-t)-(D-k) = b-p-D-(A-t-k) := by omega
  have e : 22-s-b+D+(b-p-D-(A-t-k))+(A-t-k)=22-(s+p) := by omega
  simp only [hotPacked,hotBasisPack,_root_.RadiusMini.High.row,_root_.RadiusMini.Mixed.strip,
    ex,e,_root_.RadiusMini.Trial.add,←listSums,downEq]
  rw [mul_right_comm _ _ ((2048*B+8)^(A-t-k))]
  refine congrArg (fun x : ℕ => x * (2048*B+1)^(b-p-D-(A-t-k))) (congrArg₂ (· * ·) ?_ ?_)
  · rw [sum_mul]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    change _ = _ * reverseTable (D+a) (fun j => integerGroup 22 0 b
      (laneLimit 22 (s+p)) {0} (Bands.Cohorts.ChainRim.masked m) D j a) B * _
    rw [wholeReverse _ _ _ _ _ _ (by omega),pow_add]
    ring
  refine sum_congr rfl fun j hj => ?_
  rw [mixedSeedEq _ _ _ _ _ (by omega) (Nat.le_of_lt_succ (mem_range.mp hj))]

theorem globalAt (b s p D A t k w : ℕ) (bit : Bool) (hs : s+b ≤ 22)
    (ht : t ≤ p) (hk : k ≤ D) (hot : t+k ≤ A) (cold : A+(p-t)+(D-k) ≤ b)
    (check : _root_.RadiusMini.High.verified b s p D (if bit then t else t-1) (A-t-k) w) :
    directTable (2^500) 22 0 {0} s b A p t bit D k * 2^320 ≤ w * common (2^500) 22 := by
  let y := if bit then t else t-1
  let Q := fun m : Fin 16 => hotBasisPoly (22-s-b) D (b-A-(p-t)-(D-k)) (A-t-k)
    (laneTickets 22 b s p D 0 {0} (Bands.Cohorts.ChainRim.masked m)) (hotRank s p y m)
  have ev (m : Fin 16) (B : ℕ) : (Q m).eval B = hotPacked 22 b s p D A t k y 0 {0} m B :=
    hotBasisEval _ _ _ _ _ _ _
  have ph (B : ℕ) : (∑ m : Fin 16,Q m).eval B =
      _root_.RadiusMini.High.together B b s p D y (A-t-k) := by
    rw [eval_finsetSum,globalCombine B b s p D A t k y hs ht hk hot cold]
    exact sum_congr rfl fun m _ => ev m B
  have fit : (∑ m : Fin 16,Q m).eval 1 < _root_.RadiusMini.Trial.base :=
    (ph 1).trans_lt check.1
  have single (m : Fin 16) : (Q m).eval 1 < _root_.RadiusMini.Trial.base := by
    rw [eval_finsetSum] at fit
    exact (single_le_sum (f:=fun m => (Q m).eval 1) (fun _ _ => Nat.zero_le _) (mem_univ m)).trans_lt fit
  have ready (m : Fin 16) : hotPacked 22 b s p D A t k y 0 {0} m 1 < _root_.RadiusMini.Trial.base :=
    (ev m 1).symm.trans_lt (single m)
  refine (Nat.mul_le_mul_right _ (hotTable hs ht hk hot cold (by decide) 0 {0} bit _ ready)).trans ?_
  have hy : (if bit then t else t-1) = y := rfl
  simp only [hy,←ev,polynomial_limb _ _ (single _),←mul_sum,←finsetSum_coeff,
    ←polynomial_limb _ _ fit,ph]
  rw [mul_comm (2048^(3*22)*D.factorial),←Nat.descFactorial_self,←downEq]
  exact check.2
theorem globalPilot : directTable (2^500) 22 0 {0} 6 16 2 1 1 true 13 0 * 2^320 ≤
      _root_.RadiusMini.High.sampleHigh * common (2^500) 22 :=
  globalAt 16 6 1 13 2 1 0 _ true (by decide) (by decide) (by decide) (by decide)
    (by decide) _root_.RadiusMini.High.high_ok
#print axioms globalPilot
end Long
end Joint
end LatePair
end Duty
end

section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open MenuDP
open Bands.Cohorts.ChainRim.Adjusted.Tight
set_option maxHeartbeats 490000
set_option maxRecDepth 34000
set_option exponentiation.threshold 1500000


def dScale (D : ℕ) (m : Mask) := WarmMini.Neck22.byDegree D (slotPosition m)

theorem degreeGroup (b lim : ℕ) (v : Mask) (D j a : ℕ) (hd : D ≤ 22) :
    integerGroup 22 0 b lim m v D j a * 1000000 ≤
      integerGroup 22 0 b lim {0} v D j a * dScale D m := by
  rw [Long.anyCount 22 b 8 lim m,Long.anyCount 22 b 8 lim {0}]
  have hh (big : Bool) (x h : ℕ) (hx : x ≤ D) (hh : h ≤ x) :
      initialRows 22 0 14 m big x 0 h * 1000000 ≤
        initialRows 22 0 14 {0} big x 0 h * dScale D m :=
    (allCostLe22 m big (slotPosition m) (placeSlot m) x h (by omega) hh).trans
      (Nat.mul_le_mul_left _ (WarmMini.Neck22.increase ⟨x,by omega⟩ ⟨D,by omega⟩ hx (slotPosition m)))
  simp only [integerGroup,sparseCell,loopEq,sum_mul]
  refine sum_le_sum fun B _ => sum_le_sum fun r _ => sum_le_sum fun x _ =>
    sum_le_sum fun h hx => ?_
  rw [mem_range] at hx
  split
  · unfold raiseTicket
    rw [mul_right_comm _ _ 1000000,mul_right_comm _ _ (dScale D m),mul_right_comm _ _ 1000000,mul_right_comm _ _ (dScale D m),mul_right_comm _ _ 1000000,mul_right_comm _ _ (dScale D m)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (hh B.high x h (by omega) (by omega))))
  simp

theorem degreeRatio22 (unit b s p D A t k : ℕ) (bit : Bool) (hd : D ≤ 22) :
    directTable unit 22 0 m s b A p t bit D k * 1000000 ≤
      directTable unit 22 0 {0} s b A p t bit D k * (dScale D m) := by
  simp only [directTable,sum_mul]
  refine sum_le_sum fun v _ => sum_le_sum fun j _ => ?_
  rw [mul_assoc,mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  simp only [directRow,sum_mul]
  refine sum_le_sum fun a _ => sum_le_sum fun k _ => ?_
  unfold dotDigit
  rw [mul_right_comm _ _ 1000000,mul_right_comm _ _ (dScale D m),mul_right_comm _ _ 1000000,mul_right_comm _ _ (dScale D m),mul_right_comm _ _ 1000000,mul_right_comm _ _ (dScale D m)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (degreeGroup _ _ _ _ _ _ hd)))



abbrev FullGrid := ℕ → MixedGrid
def DegreePaid (W : FullGrid) := ∀ b ≤ 22, ∀ s, s+b ≤ 22 → ∀ p ≤ b, ∀ D, 2 ≤ D → D ≤ b-p →
  ∀ y ≤ p, ∀ γ ≤ b-p-D, _root_.RadiusMini.High.verified b s p D y γ (W b s p D y γ)

def degreePrice (W : FullGrid) (m : Mask) (b s A p t : ℕ) : Channel :=
  fun bit D k =>
    if D ≤ 1 then 0 else
      ((W b s p D (if bit then t else t-1) (A-t-k) * dScale D m : ℕ):ℚ) /
        (((1000000:ℕ) * 2^320:ℕ):ℚ)

theorem degreeRow {b s A p t D k : ℕ} (bit : Bool)
    (lim : s+b ≤ 22) (hp : p ≤ b) (ht : t ≤ p) (hd : D ≤ b-p) (hk : k ≤ D)
    (hot : t+k ≤ A) (cold : A+(p-t)+(D-k) ≤ b)
    {W : FullGrid} (paid : DegreePaid W) :
    numericTable (2^500) 22 0 m s b A p t bit D k ≤ degreePrice W m b s A p t bit D k := by
  simp only [numericTable,degreePrice]
  split
  · rename_i h
    have a := degreeRatio22 (m:=m) (2^500) b s p D A t k bit (by omega)
    have z : directTable (2^500) 22 0 {0} s b A p t bit D k = 0 := by
      simp only [directTable,directRow,dotDigit,Long.anyCount 22 b 8,emptyGroup22 _ _ h,zero_mul,sum_const_zero,mul_zero]
    rw [z,zero_mul] at a
    have e : directTable (2^500) 22 0 m s b A p t bit D k = 0 := by omega
    rw [e,Nat.cast_zero,zero_div] <;> exact le_rfl
  rename_i h
  have hpos : 0 < (common (2^500) 22 : ℚ) := by
    unfold common Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator MenuDP.precision
    positivity
  exact applyRatio (degreeRatio22 (m:=m) (2^500) b s p D A t k bit (by omega))
    (Long.globalAt b s p D A t k (W b s p D (if bit then t else t-1) (A-t-k)) bit lim ht hk hot cold
      (paid b (by omega) s lim p (by omega) D (by omega) hd (if bit then t else t-1) (by split <;> omega)
        (A-t-k) (by omega))) hpos

def degreeQuote (W : FullGrid) (freq : Code → ℕ) : Stack :=
  let b := mass freq (fun _ => 1)
  fun m _ s => if s+b ≤ 22 then max 0 (lookup b (mass freq (fun c => c.2.2.2)) freq
    (degreePrice W m b s (mass freq (fun c => c.2.2.2)))) else 0

theorem fullProfile {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (ok : Possible 22 0 w E L freq)
    {W : FullGrid} (paid : DegreePaid W) :
    ValidCell 22 16 0 false false (E+L) freq (degreeQuote W freq) := by
  intro m hm t s
  constructor
  · unfold degreeQuote
    split
    · exact le_max_left ..
    exact le_rfl
  intro μ offer
  have hn : (Partial.due false 0 m).card = 0 := by rw [noDue22];rfl
  let b := mass freq (fun _ => 1)
  have eb : mass freq (fun _ => 1) = b := rfl
  simp only [offeredAt,hn] at offer
  have hs : s+b ≤ 22 := by omega
  have e : μ=0 := by omega
  subst μ
  let A := mass freq (fun c => c.2.2.2)
  have ha : A ≤ b := by
    have h : A = tierSize freq 1 := by simp [A,mass,tierSize,ten,tier]
    have := sizes freq
    omega
  let M := tableDefault 22 0 m s 0 b A
  simp only [degreeQuote,show s + mass freq (fun _ => 1) ≤ 22 from hs,if_true]
  rw [shareTable ok (by decide) 16 m s 0 b A eb rfl (by omega) M]
  refine le_max_of_le_right (reachableLookup (A:=A) freq (by omega) eb rfl ?_)
  intro p hp t ht bit D hd k hk hot cold
  exact (oneDirect (n:=22) (d:=0) (u:=16) (m:=m) (b:=b) (s:=s) (p:=p) (t:=t) (bit:=bit) (D:=D) (k:=k) (by decide) (by decide) (eligible22 m hm) (by omega) ha hp ht hd M).trans
    (degreeRow bit hs hp ht hd hk hot cold paid)
#print axioms fullProfile
end Joint
end LatePair
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open Paired.Duty
set_option maxRecDepth 32000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1500000

def gridUnit := 1000000*2^320

def gridWord (W : FullGrid) (m : Mask) (b s A : ℕ) : OwnerFee :=
  fun p t bit D k => if D ≤ 1 then 0 else
    W b s p D (if bit then t else t-1) (A-t-k) * dScale D m

def ownedCell (W : FullGrid) (freq : Code → ℕ) (m : Mask) (s : ℕ) :=
  let b := mass freq (fun _ => 1)
  let A := mass freq (fun c => c.2.2.2)
  if s+b ≤ 22 then ownerPrice b A freq (gridWord W m b s A) else 0

theorem ownedQuote (W : FullGrid) (freq : Code → ℕ) (m : Mask) (t s : ℕ) :
    degreeQuote W freq m t s ≤ (ownedCell W freq m s:ℚ) / gridUnit := by
  simp only [degreeQuote, ownedCell]
  split
  · refine ownerPriceBound _ _ _ _ _ _ ?_
    intro p t bit D k
    simp only [degreePrice,gridWord,gridUnit]
    split <;> simp
  simp

def gridTotal (W : FullGrid) (freq : Code → ℕ) (k : ℕ) (L : Bool → ℕ) (v : Bool) :=
  ∑ m ∈ Paired.Duty.selected 0 false false,∑ s ∈ range (populationSize k L + 1),
    unitCoeff 16 7 k L ∅ v m s * ownedCell W freq m s

def gridScale (k : ℕ) (L : Bool → ℕ) := gridUnit * 23120^(populationSize k L + 1)

theorem gridSum (W : FullGrid) (freq : Code → ℕ) (k : ℕ) (L : Bool → ℕ) (v : Bool) (t : ℕ) :
    (∑ m ∈ Paired.Duty.selected 0 false false,
      Paired.ticketPrice 16 7 k L ∅ v m (degreeQuote W freq m t)) ≤
        (gridTotal W freq k L v:ℚ) / gridScale k L := by
  have d : commonUnit 7 k L = (23120:ℚ)^(populationSize k L + 1) := by
    unfold commonUnit
    rw [show Paths.radix 7=1445 by decide]
    rw [pow_succ]
    push_cast
    rw [show (23120:ℚ)=16*1445 by norm_num,mul_pow]
    ring
  simp only [Paired.unitEq,d,gridTotal,gridScale,Nat.cast_mul,Nat.cast_sum,Nat.cast_pow,
    Nat.cast_ofNat,div_mul_eq_div_div,sum_div]
  refine sum_le_sum fun m _ => sum_le_sum fun s _ => ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (ownedQuote W freq m t s) (Nat.cast_nonneg _)
#print axioms gridSum
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
