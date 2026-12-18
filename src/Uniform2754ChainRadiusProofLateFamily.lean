import Uniform2754ChainRadiusProofLateTotal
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

open Pilot PairMenu

structure Compatible (c : Context) (j w : ℕ) : Prop where
  load : c.load = 3
  common : c.common = 2
  extra : c.extra = 0
  dark : c.dark = 3-j
  recent : c.recent - ages c.blocks = 1-j
  active : c.active = j
  radius : c.radius = 2
  occupancy : PairMenu.occupancy c.blocks = 2
  weight : PairMenu.factor c.blocks * 2^22 = (w:ℚ)

theorem compatibleFormula {c : Context} {j w : ℕ} (h : Compatible c j w)
    (far : Bool) (ns : List ℕ) (l : Cards) (short : (input 0 far ns []).length=2)
    (ok : availableCards l.reverse) :
    PackedRow.finalPrice c 0 far ns [] l =
      w * lateValue j (input 0 far ns []) l := by
  by_cases small : l.length ≤ 2
  · have ready : availableCards [] := by simp [availableCards]
    have fr (l' : Cards) : finalRates c 2 l.length l' =
        finalRates (Pilot.actual 0).ctx 2 l.length l' := by
      cases l' with
      | nil => rfl
      | cons t ts =>
        rw [finalRates,h.load,h.radius]
        rfl
    unfold PackedRow.finalPrice listPrice lateValue
    dsimp only
    rw [if_pos ⟨ready,ok⟩,List.length_reverse,short,if_pos small,h.common,h.extra,h.load,
      fullEval _ h.occupancy _ small,h.recent,h.dark,h.active,fr,←h.weight]
    ring
  rw [aboveLimit _ h.common h.extra _ _ _ (not_le.mp small),lateValue,if_neg small,mul_zero]

theorem traceScale (ds : List (Fin 4)) (w : ℚ) (G : Cards → ℚ) :
    trace ds (fun a => w * G a) = w * trace ds G := by
  induction ds generalizing G with
  | nil => rfl
  | cons i ds ih =>
    rw [trace,trace,ih (fun b => G (A i::b)),ih (fun b => G (B i::B i::b))]
    ring

theorem compatibleFee {c : Context} {j w : ℕ} (h : Compatible c j w)
    (v : Mask) (b : Fin 4 → ℕ) (far : Bool) (ns : List ℕ)
    (short : (input 0 far ns []).length=2) :
    atLate c v b far ns =
      w * trace (slots (fun i => i ∈ v)) (lateValue j (input 0 far ns [])) := by
  have start : earlySlots {0} 0 [0,1,2,3] = [] := by simp [earlySlots,Witness.suffix]
  unfold atLate PackedRow.oneMask
  rw [start,stackList,h.load,←traceScale]
  exact (squash (fun i => i ∈ v) (PackedRow.finalPrice c 0 far ns [])
    (aboveLimit _ h.common h.extra far ns)).trans (traceEq _ _ _ (fun l hl =>
      compatibleFormula h far ns l short hl))

theorem compatibleBill {c : Cell} {j w : ℕ} (h : Compatible c.ctx j w)
    (wh : c.withheldCount=0) (lim : c.limit=1) (v : Mask) :
    max 0 (c.bill 3 0 {0} v (program 3 0)) = w * menuPrice 0 {0} startG choiceR v 0 j := by
  rw [Cell.bill,wh,lim,shrinkLate _ h.common,compatibleFee h _ _ false _ (by rfl),
    compatibleFee h _ _ true _ (by rfl),menuEq,value,mul_max_of_nonneg _ _ (by positivity),mul_zero]
  congr 1
  ring

#print axioms compatibleBill

def base3 (g : Fin 3 → Status) (r : Fin 3 → Choice) :=
  stats 0 g r (afterwards 7 g defer r) (univ \ Cohorts.live (afterwards 7 g defer r))
def head3 (r : Fin 3 → Choice) (u : Data8) (j : ℕ) :=
  adjust (radiusAt r) (dataCell 0 r u j)

structure Family (g : Fin 3 → Status) (r : Fin 3 → Choice) (w : ℕ) : Prop where
  domain : Paired.History2754Arrival.domain 7 g
  live : (Cohorts.live (afterwards 7 g defer r)).card = 1
  muted : (mutedSet r).card = 0
  count : base3 g r .count = 2
  shared : base3 g r .shared = 2
  balance : (base3 g r) .age = ages (head3 r (base3 g r) 0).ctx.blocks
  occupancy : PairMenu.occupancy (head3 r (base3 g r) 0).ctx.blocks = 2
  weight : PairMenu.factor (head3 r (base3 g r) 0).ctx.blocks * 2^22 = (w:ℚ)

variable {g3 : Fin 3 → Status} {r3 : Fin 3 → Choice} {w : ℕ}
theorem familyMenu (h : Family g3 r3 w) (j : ℕ) (v : Mask) :
    menuPrice 0 {0} g3 r3 v 0 j = w * menuPrice 0 {0} startG choiceR v 0 j := by
  have eq : menuPrice 0 {0} g3 r3 v 0 j =
      max 0 ((head3 r3 (base3 g3 r3) j).bill 3 0 {0} v (program 3 0)) := by
    simp only [menuPrice,head3,base3,Prod.snd_zero,tsub_zero]
  rw [eq]
  apply compatibleBill
  · refine ⟨rfl,h.shared,?_,rfl,?_,rfl,?_,h.occupancy,h.weight⟩
    · change base3 g3 r3 .count - base3 g3 r3 .shared = 0
      rw [h.count,h.shared]
    · change 3-j-base3 g3 r3 .count + base3 g3 r3 .age -
        ages (head3 r3 (base3 g3 r3) 0).ctx.blocks = 1-j
      rw [h.count,h.balance]
      omega
    · change radiusAt r3 = 2
      rw [radiusAt,if_pos h.muted]
  · change (∑ i,withheld 0 (r3 i)) = 0
    rw [Sparse.totalDebit,h.muted]
    simp [Sparse.debit]
  · change (if 3-base3 g3 r3 .count ≤ 5 then 3-base3 g3 r3 .count else
      min 3 (blockLimit (3-base3 g3 r3 .count))) = 1
    rw [h.count]
    rfl

theorem familyPrice (h : Family g3 r3 w) (u : ℕ) (v : Mask) :
    priceRow u 0 {0} g3 r3 v 0 = w * priceRow u 0 {0} startG choiceR v 0 := by
  rw [reachedDot _ _ h.domain (emptyReached _ _) (by exact Nat.zero_lt_succ 25),
      reachedDot _ _ dom (emptyReached _ _) (by exact Nat.zero_lt_succ 25),
      h.live,show (Cohorts.live (afterwards 7 startG defer choiceR)).card=1 from live_eq,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [familyMenu h]
  ring

theorem familyTotal (h : Family g3 r3 w) (u : ℕ) :
    total8 (afterwards 7 g3 defer r3) u (radiusPrice 0 {0} g3 r3) ≤
      w * (1343216174905402685216298061504902100:ℚ) / 2^180 := by
  have bound (v : Mask) :
      priceRow u 0 {0} g3 r3 v 0 * ((2^180:ℕ):ℚ) ≤ ((w*ticks (indexOf v):ℕ):ℚ) := by
    have p := tickPay u (indexOf v) (indexLow v)
    rw [rebuild] at p
    rw [familyPrice h,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
    exact mul_le_mul_of_nonneg_left p (by positivity)
  have t := Sparse.totalPair (d:=0) (m:={0}) (r:=r3) u h.domain (by decide) (by decide)
    (by rw [h.muted];decide) (scale:=2^180) (by positivity) (fun v => w*ticks (indexOf v))
    h.shared.le bound
  rw [←mul_sum,tickTotal,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat] at t
  exact t

#print axioms familyTotal

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
