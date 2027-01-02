import Uniform2754ChainRadiusProofJointShiftLightQuoteTest
import Uniform2754ChainWarmProofBulkFronts
import Uniform2754ChainWarmProofBulkRears
import Uniform2754ChainWarmProofBulkCell
import Uniform2754ChainRadiusProofJointShiftLightChoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
section
section
section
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





theorem noneThree (R : ℕ) (d : Fin 4) (l : Mask) (b A D k : ℕ) (a : Bool)
    (hb : b≤3) (hd : D≤b) :
    cubeFees R 3 d l 0 b 0 A 0 0 a D k = 0 := by
  rw [←quoteFeesEq]
  apply emptyQuote
  change D + (3-0-0-(b-0)) ≤ 3
  omega

def residualThree (R : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask) :=
  let p := 1-s
  let b := 3-w.k
  let F := quoteFees R 3 d m 0 b s w.x
  if s=w.k then
    ∑ t ∈ admissibleAges b w.x p, ∑ k ∈ range 3,
      coldRows 3 d w 0 0 (p-t) (2-k) *
        (hotRows 3 d w 0 0 t k * F p t false 2 k + quietRows 3 d w 0 0 t k * F p t true 2 k)
  else 0

theorem residualThreeEq (R : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask)
    (hs : s≤w.k) (hw : w.k≤1) :
    cutLanes 3 d w (3-w.k) 1 (cubeFees R 3 d m 0 (3-w.k) s w.x) =
      residualThree R d w s m := by
  unfold cutLanes residualThree
  dsimp only
  rw [quoteFeesEq]
  have z (p : ℕ) (hp : p ∈ range (min 26 (3-w.k-1))) (ne : s≠w.k ∨ p≠1-s) :
      s=0 ∧ p=0 := by rw [mem_range] at hp;omega
  split
  · next eq =>
    rw [sum_eq_single (1-s)]
    · refine sum_congr rfl fun t _ => ?_
      rw [sum_eq_single 2]
      · intro D hd nd
        rw [mem_Ico] at hd
        omega
      · intro h
        rw [mem_Ico] at h
        omega
    · intro p hp ne
      obtain ⟨e,rfl⟩ := z p hp (Or.inr ne)
      rw [e]
      refine sum_eq_zero fun t ht => sum_eq_zero fun D hd => sum_eq_zero fun k _ => ?_
      have et := mem_range.mp (mem_filter.mp ht).1
      rw [mem_Ico] at hd
      rw [show t=0 by omega]
      simp only [noneThree R d m (3-w.k) w.x D k _ (by omega) (by omega),mul_zero,add_zero]
    · intro h
      rw [mem_range] at h
      omega
  · next ne =>
    refine sum_eq_zero fun p hp => sum_eq_zero fun t ht => sum_eq_zero fun D hd =>
      sum_eq_zero fun k _ => ?_
    obtain ⟨e,rfl⟩ := z p hp (Or.inl ne)
    subst s
    have et := mem_range.mp (mem_filter.mp ht).1
    rw [mem_Ico] at hd
    rw [show t=0 by omega]
    simp only [noneThree R d m (3-w.k) w.x D k _ (by omega) (by omega),mul_zero,add_zero]

#print axioms residualThreeEq
end WideFinal
end

section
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
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk

def threeGroup (y f g : ℕ) := sumTo (fun r => upperCell 2 y 0 r f g) 4
theorem threeGroupLe (d : Fin 4) (b : ℕ) (m v : Mask) (y : ℕ)
    (first : m ∈ Bands.first d) :
    integerGroup 3 d b 1 m v 2 y 0 ≤ threeGroup y m.card v.card := by
  unfold integerGroup threeGroup
  rw [sum_eq_single_of_mem Region.short (by simp),sumTo_eq]
  · refine sum_le_sum fun r _ => ?_
    exact upperCellBound (count:=3-b) (lim:=1) (by decide) (by omega)
      (frontMenu d m first) (fun _ => backMenu v 1 le_rfl)
  intro B _ h
  simp only [sparseCell,loopEq]
  refine sum_eq_zero fun r _ => sum_eq_zero fun x _ => sum_eq_zero fun k hk => ?_
  rw [mem_range] at hk
  split
  · cases B
    · contradiction
    · simp [leftWeight, Region.left,show ¬12 < x by omega]
    · simp [rightWeight, Region.right,show ¬12 < 2-x+r by omega]
  rfl

def threeRow (z : Cell) (f g k : ℕ) :=
  sumTo (fun j => threeGroup j f g * (Nat.factorial 2 * z.ctx.extra.descFactorial 0) *
    sleepy (bare z.ctx.active) (tailSleep z 2 k 0) (z.ctx.recent-k-0) j *
      2048^(4*3-(2+0+tailSleep z 2 k 0))) 4

theorem threeRowLe (z : Cell) (d : Fin 4) (b : ℕ) (m v : Mask) (k : ℕ)
    (first : m ∈ Bands.first d) (ex : z.ctx.extra=0) (lim : z.limit=1) :
    directRow z 3 d b m v 2 k ≤ threeRow z m.card v.card k := by
  simp only [directRow,threeRow,sumTo_eq,ex,zero_add,sum_range_one,dotDigit,lim]
  refine sum_le_sum fun j _ => ?_
  iterate 3 apply Nat.mul_le_mul_right
  exact threeGroupLe d b m v j first

#print axioms threeRowLe
end WideFinal
end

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
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk


def threeTable (d : Fin 4) (b f s A p t : ℕ) (a : Bool) (k : ℕ) :=
  ∑ v : Mask, sumTo (fun j =>
    multiply (cubeRank s v p (if a then t else t-1) j) (fun _ =>
      threeRow (neutral 3 d s 0 b A p t j) f v.card k)) 2

def threeFee (R : ℕ) (d : Fin 4) (b f s A p t : ℕ) (a : Bool) (k : ℕ) :=
  topDiv (threeTable d b f s A p t a k) R (LatePair.Joint.common (2^500) 3)

theorem threeFeeBound (R : ℕ) (d : Fin 4) (m : Mask) (s A t : ℕ) (a : Bool) (k : ℕ)
    (first : m ∈ Bands.first d) (hs : s≤1) :
    quoteFees R 3 d m 0 (3-s) s A (1-s) t a 2 k ≤
      threeFee R d (3-s) m.card s A (1-s) t a k := by
  rw [quoteFeesEq]
  unfold cubeFees threeFee
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  simp only [cubeTable,threeTable,sumTo_eq,multiplyEq,if_true]
  refine sum_le_sum fun v _ => ?_
  rw [show 3+1=4 by rfl]
  have eq : s+(1-s)=1 := by omega
  rw [sum_range_add _ 2 2]
  have z (j : ℕ) : cubeRank s v (1-s) (if a then t else t-1) (2+j)=0 := by
    simp only [cubeRank,if_neg (show ¬ 2+j ≤ s+(1-s) by omega)]
  simp only [z,zero_mul,sum_const_zero,add_zero]
  refine sum_le_sum fun j _ => Nat.mul_le_mul_left _ (threeRowLe _ _ _ _ _ _ first ?_ ?_)
  · change 3-s-(1-s)-((3-s)-(1-s))=0
    omega
  · interval_cases s <;> rfl

#print axioms threeFeeBound
end WideFinal
end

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
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk



def shardRow (f g i h : ℕ) :=
  let x := h-i
  let e := max (1-i) x
  sumTo (fun j => threeGroup j f g * 2 *
    sleepy (bare i) e x j * 2048^(10-e)) 4

def shard (R f s y h : ℕ) :=
  topDiv (∑ v : Mask, sumTo (fun i =>
    multiply (cubeRank s v (1-s) y i) (fun _ => shardRow f v.card i h)) 2)
    R (LatePair.Joint.common (2^500) 3)

theorem shardEq (R : ℕ) (d : Fin 4) (f s A t : ℕ) (a : Bool) (k : ℕ)
    (hs : s≤1) (ht : t≤A) :
    threeFee R d (3-s) f s A (1-s) t a k =
      shard R f s (if a then t else t-1) (1+A-t-k) := by
  unfold threeFee threeTable shard
  refine congrArg (fun x => topDiv x R (LatePair.Joint.common (2^500) 3)) ?_
  refine sum_congr rfl fun v _ => ?_
  simp only [sumTo_eq,multiplyEq]
  refine sum_congr rfl fun i hi => congrArg (Nat.mul _) ?_
  rw [mem_range] at hi
  let z := neutral 3 d s 0 (3-s) A (1-s) t i
  have recent : z.ctx.recent-k-0=1+A-t-k-i := by
    change 3-i-(3-s-(1-s))+(3-s-(3-s)+A-t)-k-0 = _
    omega
  have age : tailSleep z 2 k 0=max (1-i) (1+A-t-k-i) := by
    unfold tailSleep
    rw [recent]
    change max (3-i-(2+0)) _ = _
    rw [show 3-i-(2+0)=1-i by omega]
  change threeRow z f v.card k = _
  have step (b : ℕ) : 4*3-(2+0+b)=10-b := by omega
  have active : z.ctx.active = i := rfl
  simp only [threeRow,shardRow,recent,age,Nat.descFactorial_zero,mul_one,step,active,
    show Nat.factorial 2 = 2 by rfl]
#print axioms shardEq
end WideFinal
end

section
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
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk




theorem shardFree (R f s y h : ℕ) (hf : f ≠ 1) : shard R f s y h = 0 := by
  have free (j g : ℕ) : threeGroup j f g=0 := by
    simp only [threeGroup,upperCell,sumTo_eq,loopEq]
    refine sum_eq_zero fun r _ => ?_
    rw [if_neg (by decide : ¬ 2 < 2)]
    refine sum_eq_zero fun a _ => sum_eq_zero fun k _ => ?_
    split
    · have z : upF f a k=0 := by unfold upF;split <;> first | rfl | omega
      simp [z,raiseTicket]
    rfl
  simp only [shard,shardRow,sumTo_eq,multiplyEq,free,zero_mul,mul_zero,sum_const_zero,zeroTop]

def soloThree (R : ℕ) (d : Fin 4) (w : Window) :=
  let p := 1-w.k
  ∑ t ∈ admissibleAges (3-w.k) w.x p, ∑ k ∈ range 3,
    let h := 1+w.x-t-k
    coldRows 3 d w 0 0 (p-t) (2-k) *
      (hotRows 3 d w 0 0 t k * shard R 1 w.k (t-1) h +
       quietRows 3 d w 0 0 t k * shard R 1 w.k t h)

theorem soloThreeLe (R : ℕ) (d : Fin 4) (w : Window) (m : Mask)
    (hm : m ∈ Bands.first d) (hw : w.k≤1) :
    residualThree R d w w.k m ≤ if m.card=1 then soloThree R d w else 0 := by
  unfold residualThree
  dsimp only
  rw [if_pos rfl]
  let B (t k : ℕ) := fun a : Bool =>
    shard R m.card w.k (if a then t else t-1) (1+w.x-t-k)
  trans ∑ t ∈ admissibleAges (3-w.k) w.x (1-w.k), ∑ k ∈ range 3,
    coldRows 3 d w 0 0 (1-w.k-t) (2-k) *
      (hotRows 3 d w 0 0 t k * B t k false + quietRows 3 d w 0 0 t k * B t k true)
  · refine sum_le_sum fun t ht => sum_le_sum fun k _ => ?_
    have g (a : Bool) := threeFeeBound R d m w.k w.x t a k hm hw
    have u (a : Bool) := (g a).trans_eq (shardEq _ _ _ _ _ _ a _ hw (mem_filter.mp ht).2.1)
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (u false))
      (Nat.mul_le_mul_left _ (u true)))
  split
  · next h => simp [B,soloThree,h]
  · next h => simp [B,shardFree R m.card _ _ _ h]

#print axioms soloThreeLe
end WideFinal
end

section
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
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk

def rates : ℕ → ℕ → ℕ → ℕ
  | 1,0,0 => 2929955967310611543815155890405808459584685817602112908541186867892479067206082622548
  | 1,0,1 => 2940509388060683784860299587402441129319694129911013415195595795584585816045943464620
  | 1,0,2 => 6520068956714945420064712683354546675148652665919963556722244671481142395951029212585
  | 1,0,3 => 12372889410093747478500991947829842613532512468291733273296052007906376697196418138496
  | 0,0,0 => 173220701699055857643144503135939951779194130083666144419112871851303956889050719
  | 0,0,1 => 173351324281974408838751036031829951088489332681176485799212286031808701071183545
  | 0,0,2 => 357264543484845418671371655300350623328623906070257289509906308003713576043061063
  | 0,0,3 => 645166929403918093602043700485934294582716791975042539475250228247362963697581761
  | _,_,_ => 0

theorem check100 : shard gridUnit 1 1 0 0 = rates 1 0 0 := by decide +kernel
theorem check101 : shard gridUnit 1 1 0 1 = rates 1 0 1 := by decide +kernel
theorem check102 : shard gridUnit 1 1 0 2 = rates 1 0 2 := by decide +kernel
theorem check103 : shard gridUnit 1 1 0 3 = rates 1 0 3 := by decide +kernel
theorem check000 : shard gridUnit 1 0 0 0 = rates 0 0 0 := by decide +kernel
theorem check001 : shard gridUnit 1 0 0 1 = rates 0 0 1 := by decide +kernel
theorem check002 : shard gridUnit 1 0 0 2 = rates 0 0 2 := by decide +kernel
theorem check003 : shard gridUnit 1 0 0 3 = rates 0 0 3 := by decide +kernel
theorem check010 : shard gridUnit 1 0 1 0 = rates 0 1 0 := by decide +kernel
theorem check011 : shard gridUnit 1 0 1 1 = rates 0 1 1 := by decide +kernel
theorem check012 : shard gridUnit 1 0 1 2 = rates 0 1 2 := by decide +kernel
theorem check013 : shard gridUnit 1 0 1 3 = rates 0 1 3 := by decide +kernel
theorem prices (s y h : ℕ) (hs : s≤1) (hy : y≤1-s) (hh : h≤3) :
    shard gridUnit 1 s y h = rates s y h := by
  have order : (s=0 ∧ y=0) ∨ (s=0 ∧ y=1) ∨ (s=1 ∧ y=0) := by omega
  rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> interval_cases h
  · exact check000
  · exact check001
  · exact check002
  · exact check003
  · exact check010
  · exact check011
  · exact check012
  · exact check013
  · exact check100
  · exact check101
  · exact check102
  · exact check103
#print axioms prices
end WideFinal
end

section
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
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk





def oneMask (R : ℕ) (i : Fin 3) (d : Fin 4) (w : Window) (E L : ℕ) :=
  let z := advance w E L
  let H := fun t : Bool => if t then L else E
  if z.k≤1 then
    weight 5 (Event.width i) w.k H 3 (3-z.k) (E+L) z.k ∅ {d} * soloThree R d z
  else 0

theorem oneMaskLe (R : ℕ) (i : Fin 3) (d : Fin 4) (w : Window) (E L : ℕ)
    (hi : w.k+E+L≤3) :
    contracted 5 R i 3 d false false w E L ≤ oneMask R i d w E L := by
  refine (boundThree _ _ _ _ _ _ _ _ hi).trans ?_
  unfold frontThree oneMask
  dsimp only
  split
  · next hl =>
    rw [sum_eq_single_of_mem (advance w E L).k (mem_range.mpr (Nat.lt_succ_self _))]
    · have mem : {d} ∈ Paired.Duty.selected d false false :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simp⟩,Or.inl rfl⟩
      rw [sum_eq_single_of_mem _ mem]
      · split
        · next h =>
          have x := card_eq_zero.mp h
          have good : {d} ∈ Bands.first d := mem_filter.mpr ⟨(mem_filter.mp mem).1,x⟩
          rw [residualThreeEq _ _ _ _ _ le_rfl hl,x]
          apply Nat.mul_le_mul_left
          simpa only [card_singleton,if_true] using soloThreeLe R d _ _ good hl
        · exact Nat.zero_le _
      · intro m hm ne
        split
        · next h =>
          have hm' := (mem_filter.mp hm).1
          have good : m ∈ Bands.first d := mem_filter.mpr ⟨hm',card_eq_zero.mp h⟩
          have diff : m.card ≠ 1 := by
            intro c
            obtain ⟨b,rfl⟩ := card_eq_one.mp c
            exact ne (by rw [mem_singleton.mp (mem_filter.mp hm').2])
          have zero := soloThreeLe R d _ _ good hl
          rw [if_neg diff] at zero
          rw [residualThreeEq _ _ _ _ _ le_rfl hl,Nat.eq_zero_of_le_zero zero,mul_zero]
        rfl
    · intro s hs ne
      have hs' := Nat.le_of_lt_succ (mem_range.mp hs)
      refine sum_eq_zero fun m _ => ?_
      simp only [residualThreeEq R d _ s m hs' hl,residualThree,if_neg ne,mul_zero,ite_self]
  exact le_rfl

#print axioms oneMaskLe
end WideFinal
end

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
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk


def leanSolo (d : Fin 4) (w : Window) :=
  let p := 1-w.k
  sumTo (fun t =>
    if t ≤ w.x ∧ p+w.x ≤ 3-w.k+t then
      sumTo (fun k =>
        let h := 1+w.x-t-k
        coldLane 3 d w (p-t) (2-k) *
          (hotLane 3 d w t k false * rates w.k (t-1) h +
           hotLane 3 d w t k true * rates w.k t h)) 3
    else 0) (p+1)

theorem leanSoloEq (d : Fin 4) (w : Window) (hw : w.k≤1) :
    soloThree gridUnit d w = leanSolo d w := by
  simp only [soloThree,leanSolo,admissibleAges,sumTo_eq,← sum_filter]
  refine sum_congr rfl fun t ht => sum_congr rfl fun k _ => ?_
  obtain ⟨ht,hx,hu⟩ := mem_filter.mp ht
  rw [mem_range] at ht
  have hh : 1+w.x-t-k ≤ 3 := by omega
  simp only [coldEq,hotEq,quietEq,prices w.k (t-1) _ hw (by omega) hh,
    prices w.k t _ hw (by omega) hh]

#print axioms leanSoloEq
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
