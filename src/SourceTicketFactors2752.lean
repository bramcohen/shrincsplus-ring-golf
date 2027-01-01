import SourceTicketProduct2752
import SourceTicketFresh2752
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

#print axioms compatible
#print axioms early_constant
#print axioms steady_constant
#print axioms cook_factor
#print axioms layer_factor
#print axioms front
#print axioms rear
end TicketProduct
end MenuDP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
