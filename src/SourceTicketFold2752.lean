import SourceTicketRelation2752
import SourceTicketFresh2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option autoImplicit false
namespace MenuDP
namespace TicketProduct
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

section
def prodAt (x z : Tickets) : Tickets := fun n s j =>
  ∑ i ∈ range (n+1), ∑ a ∈ range (s+1), ∑ b ∈ range (j+1),
    x i a b * z (n-i) (s-a) (j-b)

def shiftX (x : Tickets) : Tickets := fun n s j => if n=0 then 0 else x (n-1) s j
def shiftS (x : Tickets) : Tickets := fun n s j => if s=0 then 0 else x n (s-1) j
def shiftY (x : Tickets) : Tickets := fun n s j => if j=0 then 0 else x n s (j-1)

variable (x y z : Tickets)

theorem zero : prodAt 0 z = 0 := by
  funext n s j
  simp [prodAt]

theorem unit : prodAt oneTicket z = z := by
  funext n s j
  unfold prodAt
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos n))]
  · rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos s))]
    · rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos j))]
      · simp [oneTicket]
      · intro b _ hb
        simp [oneTicket,hb]
    · intro a _ ha
      simp [oneTicket,ha]
  · intro i _ hi
    simp [oneTicket,hi]

theorem plus : prodAt (x+y) z = prodAt x z + prodAt y z := by
  funext n s j
  simp only [prodAt,Pi.add_apply,add_mul,sum_add_distrib]

theorem scale (c : ℕ) : prodAt (chargeN c x) z = chargeN c (prodAt x z) := by
  funext n s j
  simp only [prodAt,chargeN,mul_assoc,Finset.mul_sum]

theorem deg : prodAt (shiftX x) z = shiftX (prodAt x z) := by
  funext n s j
  cases n with
  | zero => simp [prodAt,shiftX]
  | succ n =>
    unfold prodAt
    rw [sum_range_succ']
    simp [shiftX,Nat.succ_sub_succ_eq_sub]

theorem mark : prodAt (shiftS x) z = shiftS (prodAt x z) := by
  funext n s j
  cases s with
  | zero => simp [prodAt,shiftS]
  | succ s =>
    simp only [shiftS,prodAt,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro i _
    rw [sum_range_succ']
    simp [Nat.succ_sub_succ_eq_sub]

theorem follow : prodAt (shiftY x) z = shiftY (prodAt x z) := by
  funext n s j
  cases j with
  | zero => simp [prodAt,shiftY]
  | succ j =>
    simp only [shiftY,prodAt,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    rw [sum_range_succ']
    simp [Nat.succ_sub_succ_eq_sub]

theorem push_form (v : Ticket) :
    push (fun _ => v) x = shiftX (chargeN v.a x + chargeN v.b (shiftY x) +
      shiftS (chargeN v.c x + chargeN v.d (shiftY x))) := by
  funext n s j
  cases n with
  | zero => rfl
  | succ n =>
    by_cases hs : s = 0 <;> by_cases hj : j = 0 <;>
      simp [push,shiftX,shiftY,shiftS,chargeN,hs,hj]

theorem push_eq (v : Ticket) :
    prodAt (push (fun _ => v) x) z = push (fun _ => v) (prodAt x z) := by
  simp only [push_form,deg,plus,scale,follow,mark]
end

section
def Graph (z x y : Tickets) : Prop := prodAt x z = y

theorem compatible (z : Tickets) : Compatible (Graph z) := by
  constructor
  · intro U f g h
    unfold Graph at *
    induction U using Finset.induction_on with
    | empty => simp only [Finset.sum_empty,zero]
    | @insert i U hi ih =>
      rw [sum_insert hi,sum_insert hi,plus,h i (by simp)]
      rw [ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]
  · intro b x y h
    exact (scale x z b).trans (congrArg (chargeN b) h)

def Constant (V : NOp) := ∀ x z, prodAt (V x) z = V (prodAt x z)

theorem early_constant (q : ℕ) (big : Bool) (C : Finset Wide.Ticket) :
    Constant (earlyI q big C) := by
  intro x z
  unfold earlyI
  split
  · exact push_eq x z (advanceCost q big (menu C earlyUnit) 0)
  · exact zero z

theorem steady_constant (q : ℕ) (big : Bool) (C : Finset Wide.Ticket) :
    Constant (Fresh.steady q big C) := by
  intro x z
  unfold Fresh.steady
  split
  · exact push_eq x z _
  · exact zero z

theorem cook_factor (R : Recipe) (V : ℕ → NOp) (hv : ∀ i, Constant (V i))
    (z : Tickets) (fuel h k : ℕ) :
    cook R V z fuel h k = prodAt (cook R V oneTicket fuel h k) z := by
  symm
  exact (compatible z).cooked R V V
    (fun i x _ e => (hv i x z).trans (congrArg (V i) e))
    (show Graph z oneTicket z from unit z) fuel h k

theorem layer_factor (J due : Fin 4 → ℕ) (rule : Rules) (n : ℕ)
    (M : Finset Wide.Ticket → Op) (V : Finset Wide.Ticket → NOp)
    (hv : ∀ C, Constant (V C)) (l : List (Fin 4)) (z : Tickets) :
    iLayer J due rule n M V z l =
      prodAt (iLayer J due rule n M V oneTicket l) z := by
  symm
  exact (compatible z).layer J due rule n M V V
    (fun C x _ e => (hv C x z).trans (congrArg (V C) e))
    (show Graph z oneTicket z from unit z) l

theorem front (q : ℕ) (big : Bool) (J due : Fin 4 → ℕ) (rule : Rules) (n : ℕ)
    (M : Finset Wide.Ticket → Op) (l : List (Fin 4)) (z : Tickets) :
    iLayer J due rule n M (earlyI q big) z l =
      prodAt (iLayer J due rule n M (earlyI q big) oneTicket l) z :=
  layer_factor J due rule n M _ (early_constant q big) l z

theorem rear (q : ℕ) (big : Bool) (J due : Fin 4 → ℕ) (rule : Rules) (n : ℕ)
    (M : Finset Wide.Ticket → Op) (l : List (Fin 4)) (z : Tickets) (hz : Triangular z) :
    iLayer J due rule n M (lateI q big) z l =
      chargeN (z 0 0 0) (iLayer J due rule n M (lateI q big) oneTicket l) +
      prodAt (iLayer J due rule n M (Fresh.steady q big) oneTicket l) (Fresh.tailPart z) := by
  rw [Fresh.rear q big J due rule n M l z hz,
      layer_factor J due rule n M _ (steady_constant q big) l (Fresh.tailPart z)]
end

variable (q : ℕ) (big : Bool) (J due : Fin 4 → ℕ) (rule : Rules) (n : ℕ)
    (M : Finset Wide.Ticket → Op)

def earlyFold : List (Fin 4) → Tickets
  | [] => oneTicket
  | i::l => prodAt (iLayer J due rule n M (earlyI q big) oneTicket [i]) (earlyFold l)

def lateFold : List (Fin 4) → Tickets
  | [] => oneTicket
  | i::l =>
    let z := lateFold l
    chargeN (z 0 0 0) (iLayer J due rule n M (lateI q big) oneTicket [i]) +
      prodAt (iLayer J due rule n M (Fresh.steady q big) oneTicket [i]) (Fresh.tailPart z)

theorem earlyFold_eq (l : List (Fin 4)) :
    earlyFold q big J due rule n M l = iLayer J due rule n M (earlyI q big) oneTicket l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [earlyFold,ih,← front q big J due rule n M [i]]
    <;> rfl

theorem lateFold_eq (l : List (Fin 4)) :
    lateFold q big J due rule n M l = iLayer J due rule n M (lateI q big) oneTicket l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have ht := Triangular.layer J due rule n M _ (Triangular.late q big) Triangular.start l
    rw [lateFold,ih]
    exact (rear q big J due rule n M [i] _ ht).symm

def stack (d : Fin 4) (m : Mask) :=
  earlyFold q big (fun _ => 8)
    (fun i => Wide.demand q (Ordinary2754.cap q) 28 i 8 - q * (2^(i.val+1)-2))
    (program q d).early (program q d).fuel7 (earlyOp q big)
    (earlySlots m d [0,1,2,3])

theorem stack_eq (d : Fin 4) (m : Mask) : stack q big d m = stackFees q d m big :=
  earlyFold_eq q big _ _ _ _ _ _

def first (d : Fin 4) (m : Mask) (far : Bool) (k : ℕ) :=
  let s := program q d
  let R := stamps s.first (stampOp q big d far)
  let V := fun i => push (advanceCost q big (firstMenu d far i))
  let T := prodAt (cook R V oneTicket s.depth 254 k) (stack q big d m)
  if far then chargeN precision (push (advanceCost q big (anchor d)) T) else T

theorem first_eq (d : Fin 4) (m : Mask) (far : Bool) (k : ℕ) :
    first q big d m far k = initialFees q d m big far k := by
  have hv : ∀ i, Constant (push (advanceCost q big (firstMenu d far i))) :=
    fun i x z => push_eq x z (advanceCost q big (firstMenu d far i) 0)
  unfold first initialFees
  dsimp only
  rw [stack_eq,← cook_factor _ _ hv]

def last (h : ℕ) (v : Mask) : Tickets :=
  let s := program q 0
  let dueAt := fun r i => floorDue q (Ordinary2754.cap q) i r
  let tail := lateFold q big ceilingDepth (dueAt q) s.late s.fuel8 (later q big)
    (menuSlots (fun i => i ∈ v))
  match Wide.History2754.firstLoss (fun i => i ∈ v) [0,1,2,3] with
  | some i =>
    if 2 ≤ i.val ∧ (∀ j,j ∈ v → j=i) then
      iLayer ceilingDepth (dueAt h) s.late s.fuel8 (later q big) (lateI q big) oneTicket [i]
    else tail
  | none => tail

theorem last_eq (h : ℕ) (v : Mask) : last q big h v = finalRows q h v big := by
  unfold last finalRows
  dsimp only
  simp only [lateFold_eq]
  all_goals
    cases Wide.History2754.firstLoss (fun i => i ∈ v) [0,1,2,3] with
    | none => rfl
    | some i => rfl

end TicketProduct
end MenuDP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
