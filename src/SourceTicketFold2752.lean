import SourceTicketFactors2752
/-! SourceLean2752.md, Single-slot reconstruction of installed tables. -/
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

#print axioms earlyFold_eq
#print axioms lateFold_eq
#print axioms stack_eq
#print axioms first_eq
#print axioms last_eq
end TicketProduct
end MenuDP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
