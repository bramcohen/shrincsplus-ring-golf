import Uniform2754ChainRadiusProofJointTrial22
import Uniform2754ChainRadiusProofJointRoll22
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
open _root_.RadiusMini.Trial
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 320000

theorem feesComputed :
    ∀ c : Fin 6, ∀ j : Fin 23, c.val+j.val ≤ 22 →
      ChainRim.nums c.val j.val = _root_.RadiusMini.Trial.fee c.val j.val := by decide +kernel

theorem sameSleep {u n j : ℕ} (hu : u < 6) (hj : u+n+j ≤ 22) (k : ℕ) :
    sleepy (bare u) n k j = _root_.RadiusMini.Trial.sleep u n k j := by
  induction n generalizing k j with
  | zero =>
    rw [sleepy,bare,if_neg (by omega),_root_.RadiusMini.Trial.sleep]
    exact feesComputed ⟨u,hu⟩ ⟨j,by omega⟩ (show u+j ≤ 22 by omega)
  | succ n ih =>
    rw [sleepy,_root_.RadiusMini.Trial.sleep,
      PackedRow.MenuDP.BatchMenu.Scalar.Direct.viaMini,
      PackedRow.MenuDP.BatchMenu.Scalar.Direct.viaMini,
      ih (j:=j) (by omega),ih (j:=j+1) (by omega)]

theorem samePrice {u D a j : ℕ} (p : ℕ) (hu : u ≤ 8+p) (hp : p+D ≤ 8)
    (ha : a ≤ 6) (hj : j ≤ D+a) :
    slice22 p D u a j = _root_.RadiusMini.Trial.price p D u a j := by
  unfold slice22 _root_.RadiusMini.Trial.price
  split
  · rfl
  exact sameSleep (by omega) (by omega) _

theorem downEq (n a : ℕ) :
    mulDown n a = n.descFactorial a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [mulDown,Nat.descFactorial_succ,ih]

theorem chooseEq {n r : ℕ} :
    mulDown n r / mulDown r r = n.choose r := by
  rw [downEq,downEq,Nat.descFactorial_self,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

#print axioms samePrice
end Joint
namespace Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight MenuDP
open _root_.RadiusMini.Trial
set_option maxRecDepth 32000
set_option exponentiation.threshold 350000

theorem firstEq22 (x h : ℕ) (hx : x ≤ 8) (hh : h ≤ x) :
    front22 x h = _root_.RadiusMini.Trial.first x h := by
  have eq : ∀ x h : Fin 9, front22 x.val h.val = _root_.RadiusMini.Trial.first x.val h.val := by
    decide +kernel
  exact eq ⟨x,by omega⟩ ⟨h,by omega⟩

theorem limbEq22 (m : Fin 16) (p e a j : ℕ) :
    back22 m (decide (12 < e)) p e a j = _root_.RadiusMini.Trial.back m p e a j := by
  rfl

def component (m : Fin 16) (p D j a x h r : ℕ) (B : Region) :=
  let e := D-x+a+r
  let i := j-(h-r)
  if r ≤ h ∧ x ≤ D ∧ h-r ≤ j ∧ i ≤ e then
    (raiseTicket 22 x (front22 x h) * leftWeight B r x h) *
    (raiseTicket 22 e (back22 m B.high p e a i) * rightWeight B a r e i)
  else 0

theorem componentEq (m : Fin 16) (p D j a x h r : ℕ)
    (hD : D ≤ 8) (ha : a ≤ 6) (hx : x ≤ D) (hh : h ≤ x) (hr : r ≤ h) :
    (∑ B ∈ ([.short,.early,.late] : List Region).toFinset, component m p D j a x h r B) =
      let e := D-x+a+r
      let i := j-(h-r)
      if h-r ≤ j ∧ i ≤ e then
        _root_.RadiusMini.Trial.first x h * (mulDown h r / mulDown r r) *
        _root_.RadiusMini.Trial.back m p e a i * mulDown (e-a) r * (2^42)^(44-(x+e))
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
      (raiseTicket 22 e (back22 m z.high p e a i) * rightWeight z a r e i) = _
    rw [lft,rgt,high,limbEq22,chooseEq,downEq,firstEq22 _ _ small hh]
    simp only [raiseTicket,pad]
    change _ = _ * (2^42)^(44-(x+e))
    rw [exp,pow_add]
    unfold i e
    ring
  rfl

#print axioms componentEq
end Joint
namespace Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight

theorem ticketEq (m : Fin 16) (p D j a : ℕ) (hD : D ≤ 8) (ha : a ≤ 6) :
    work22 m p D j a = _root_.RadiusMini.Trial.ticket m p D j a := by
  simp only [work22,sparseCell,loopEq]
  change (∑ B ∈ ([.short,.early,.late] : List Region).toFinset, ∑ r ∈ range 23,
    ∑ x ∈ range 23, ∑ h ∈ range (x+1), component m p D j a x h r B) =
      _
  simp only [_root_.RadiusMini.Trial.ticket,_root_.RadiusMini.Trial.add,←listSums]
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

#print axioms ticketEq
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
open Bands.Cohorts.ChainRim
open _root_.RadiusMini.Trial
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 320000

theorem maskBack : ∀ m : Fin 16, maskSlot (Bands.Cohorts.ChainRim.masked m) = m := by
  decide +kernel

def slotEquiv : Fin 16 ≃ Mask :=
  ⟨Bands.Cohorts.ChainRim.masked,maskSlot,maskBack,maskSlot_ok⟩

theorem totalEq22 (p D : ℕ) (hp : p ≤ 6) (hd : D ≤ 8-p) :
    gridFee compressedRank22 p D = _root_.RadiusMini.Trial.total p D := by
  have h : p+D ≤ 8 := by omega
  have ex : ∀ u, (neutral 22 0 8 0 8 0 p 0 u).ctx.extra = 6 := by
    intro u;change 22-8-p-(8-p)=6;omega
  unfold gridFee _root_.RadiusMini.Trial.total
  rw [←Equiv.sum_comp slotEquiv,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  refine sum_congr rfl fun m _ => ?_
  simp only [show slotEquiv m = Bands.Cohorts.ChainRim.masked m by rfl,maskBack,
    directRow,ex,_root_.RadiusMini.Trial.row,_root_.RadiusMini.Trial.mix,
    _root_.RadiusMini.Trial.add,←listSums,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  rw [sum_comm]
  refine Eq.trans (sum_subset (range_mono (show D+a+1 ≤ 22+1 by omega)) ?_).symm ?_
  · intro j _ hj
    rw [mem_range] at hj
    refine sum_eq_zero fun u hu => ?_
    rw [mem_range] at hu
    rw [digitEq22 _ _ _ _ _ _ (by omega) h (by omega),cheapDigit,
      narrowGroup _ _ _ _ _ _ _ _ _ (by omega),zero_mul,zero_mul,zero_mul,mul_zero]
  refine sum_congr rfl fun j hj => sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu hj
  rw [digitEq22 _ _ _ _ _ _ (by omega) h (by omega),cheapDigit,
    workEq22 _ _ _ _ _ hp (by omega) (by omega),ticketEq _ _ _ _ _ (by omega) (by omega),
    samePrice _ (by omega) h (by omega) (by omega),downEq,downEq,Nat.descFactorial_self]
  unfold compressedRank22
  ring

theorem fromPayments (paid : ∀ p ≤ 6, ∀ D, 2 ≤ D → D ≤ 8-p → _root_.RadiusMini.Trial.ok p D) :
    Invoice22 := by
  intro p hp D hlo hd
  rw [totalEq22 p D hp hd]
  exact paid p hp D hlo hd

#print axioms fromPayments
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
