import SourceTicketRelation2752
/-! SourceLean2752.md, Cauchy products without a polynomial quotient. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option autoImplicit false
namespace MenuDP
namespace TicketProduct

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

#print axioms zero
#print axioms unit
#print axioms plus
#print axioms scale
#print axioms deg
#print axioms mark
#print axioms follow
#print axioms push_form
#print axioms push_eq
end TicketProduct
end MenuDP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
