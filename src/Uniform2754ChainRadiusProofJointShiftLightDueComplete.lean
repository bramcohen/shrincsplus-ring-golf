import Uniform2754ChainRadiusProofJointShiftLightDueRow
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
open PhysicalSum.ChainRim
namespace WideFinal
set_option maxHeartbeats 4500000
open Bands.Cohorts.ChainRim.Narrow.Carry (finalCeiling lastLayer)
open Bands.Cohorts.ChainRim.Adjusted.Tight
open PhysicalSum.ChainRim.PackedRow.MenuDP
set_option maxHeartbeats 7500000
set_option maxRecDepth 44000
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open Wide.History2754.Draws
open Wide.History2754.Draws
open Bands.Cohorts.ChainRim.Adjusted.Tight.FourPool




set_option maxHeartbeats 850000
set_option Elab.async false


def flatDue : ℕ → ℕ → ℕ → ℕ
  | 0,0,0 => 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1,0,0 => 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2,0,0 => 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 0,0,1 => 0x84000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1,0,1 => 0x1100000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2,0,1 => 0x9000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 0,0,2 => 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1,0,2 => 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2,0,2 => 0x40000000000000000000000000000000000000000000000000000000000000000000000000000
  | 0,1,1 => 0x4200000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1,1,1 => 0x150000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2,1,1 => 0x2200000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3,1,1 => 0x12000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 0,1,2 => 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1,1,2 => 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2,1,2 => 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3,1,2 => 0x80000000000000000000000000000000000000000000000000000000000000000000000000000
  | 0,2,1 => 0x1140000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1,2,1 => 0x5b000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2,2,1 => 0xa80000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3,2,1 => 0x8800000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4,2,1 => 0x34000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 0,2,2 => 0x18000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1,2,2 => 0x900000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2,2,2 => 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3,2,2 => 0xe0000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4,2,2 => 0x400000000000000000000000000000000000000000000000000000000000000000000000000000
  | 0,2,3 => 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1,2,3 => 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2,2,3 => 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3,2,3 => 0x400000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4,2,3 => 0x1000000000000000000000000000000000000000000000000000000000000000000000000000
  | _,_,_ => 0


def fastDue (y a g : ℕ) :=
  sumTo (fun r => loop (fun x => loop (fun h =>
    let e := 2-x+a+r
    let j := y-(h-r)
    if r ≤ h ∧ x ≤ 2 ∧ h-r ≤ y ∧ j ≤ e then
      (raiseTicket 4 x (topFront x h) * h.choose r) *
      (raiseTicket 4 e (rearHigh g a e j) * (e-a).descFactorial r)
    else 0) (x+1)) 5) 5

theorem fastDueEq (a y g : ℕ) (ha : a≤2) : dueGroup y a g = fastDue y a g := by
  simp only [dueGroup,fastDue,sumTo_eq,sparseCell,loopEq]
  refine sum_congr rfl fun r hr => sum_congr rfl fun x hx => sum_congr rfl fun h hh => ?_
  rw [mem_range] at hr hx hh
  split
  · have left : leftWeight .short r x h = h.choose r :=
      if_pos ⟨by simp [Region.left] <;> omega,by omega⟩
    have right : rightWeight .short a r (2-x+a+r) (y-(h-r)) =
        (2-x+a+r-a).descFactorial r := if_pos ⟨by simp [Region.right] <;> omega,by omega⟩
    rw [left,right]
  rfl

theorem paidDue0 : ∀ g y : Fin 5,
    fastDue y.val 0 g.val = flatDue y.val 0 g.val := by
  intro g
  fin_cases g <;> decide +kernel

theorem paidDue1 : ∀ g y : Fin 5,
    fastDue y.val 1 g.val = flatDue y.val 1 g.val := by
  intro g
  fin_cases g <;> decide +kernel

theorem paidDue2 : ∀ g y : Fin 5,
    fastDue y.val 2 g.val = flatDue y.val 2 g.val := by
  intro g
  fin_cases g <;> decide +kernel

theorem flatEq (a g y : ℕ) (ha : a≤2) (hg : g≤4) (hy : y≤4) :
    dueGroup y a g = flatDue y a g := by
  rw [fastDueEq a y g ha]
  interval_cases a
  · exact paidDue0 ⟨g,by omega⟩ ⟨y,by omega⟩
  · exact paidDue1 ⟨g,by omega⟩ ⟨y,by omega⟩
  · exact paidDue2 ⟨g,by omega⟩ ⟨y,by omega⟩

#print axioms flatEq



def cheapRow (z : Cell) (g k : ℕ) :=
  sumTo (fun a => sumTo (fun j =>
    let x := flatDue j a g
    if x=0 then 0 else x *
       (Nat.factorial 2 * z.ctx.extra.descFactorial a) *
        sleepy (bare z.ctx.active) (tailSleep z 2 k a) (z.ctx.recent-k-a) j *
        2048^(4*4-(2+a+tailSleep z 2 k a))) 5) (z.ctx.extra+1)

def cheapTable (s A t : ℕ) (a : Bool) (k : ℕ) :=
  ∑ v : Mask, sumTo (fun j =>
    multiply (cubeRank s v 0 (if a then t else t-1) j) (fun _ =>
      cheapRow (neutral 4 0 s 1 2 A 0 t j) v.card k)) 2

def cheapFee (s A : ℕ) : OwnerFee :=
  fun _ t a _ k => topDiv (cheapTable s A t a k) gridUnit (LatePair.Joint.common (2^500) 4)


theorem cheapRowEq (z : Cell) (g k : ℕ) (hg : g≤4) (h : z.ctx.extra ≤ 2) :
    dueRow z g k = cheapRow z g k := by
  simp only [dueRow,cheapRow,sumTo_eq]
  refine sum_congr rfl fun a ha => sum_congr rfl fun j hj => ?_
  rw [mem_range] at ha hj
  rw [flatEq a g j (by omega) hg (by omega)]

theorem cheapTableEq (s A t : ℕ) (a : Bool) (k : ℕ) :
    dueTable s A t a k = cheapTable s A t a k := by
  simp only [dueTable,cheapTable,sumTo_eq,multiplyEq]
  refine sum_congr rfl fun v _ => sum_congr rfl fun j _ => ?_
  rw [cheapRowEq (neutral 4 0 s 1 2 A 0 t j) v.card k (by simpa using card_le_univ v) (by change 4-s-0-(2-0)≤2;omega)]

theorem cheapFeeEq (s A : ℕ) : dueFee s A = cheapFee s A := by
  funext p t a D k
  unfold dueFee cheapFee
  rw [cheapTableEq]

theorem dueLow : ∀ A : Fin 3, highFees 2 A.val (dueFee 0 A.val) ≤ dueLimit 0 := by
  simp only [cheapFeeEq]
  decide +kernel
theorem dueHigh : ∀ A : Fin 3, highFees 2 A.val (dueFee 1 A.val) ≤ dueLimit 1 := by
  simp only [cheapFeeEq]
  decide +kernel
#print axioms dueLow
#print axioms dueHigh

theorem dueValues : ∀ s : Fin 2,∀ A : Fin 3,
    highFees 2 A.val (dueFee s.val A.val) ≤ dueLimit s.val := by
  intro s A
  fin_cases s
  · exact dueLow A
  · exact dueHigh A

set_option maxHeartbeats 850000
theorem dueLiveBound (d : Fin 4) (w : Window) (s : ℕ) (m : Mask)
    (fm : frontOK d m) (gm : AllRear) (ok : s ≤ 1) (hw : w.k=2) (hx : w.x≤2) :
    cached gridUnit 4 d w s m 1 ≤ dueLimit s := by
  have start := quoted gridUnit 4 d w s m 1 1 (frontFour 1 d (4-w.k) m (by omega))
  have z := highFeesBound 4 (by decide) d w
    (quoteFees gridUnit 4 d m 1 (4-w.k) s w.x) (dueFee s w.x)
  rw [hw] at z start
  refine start.trans ?_
  refine le_trans (z ?_) (dueValues ⟨s,by omega⟩ ⟨w.x,by omega⟩)
  intro p t a D k hD h
  rw [show D=2 by omega,show p=0 by omega]
  exact dueFeeBound _ _ _ _ _ _ _ fm gm ok

#print axioms dueLiveBound
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

