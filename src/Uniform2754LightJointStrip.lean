import Uniform2754LightAdvanceFixed
import Uniform2754LightStripDigits
import Uniform2754LightTicketReuse

/-! UNTESTED. Rebuild the ticket lanes from the low continuation and
one tail. Reuse the ordinary stock menu except at stage one. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightPriceDigits Uniform2754.LightCountBill Uniform2754.LightMatrixBank

structure JointStrip where
  base : Nat → Nat → Nat → Nat
  tag : Nat → Nat → Nat
  slots : Nat → Nat
  extra : Nat → Nat
  hits : Nat → Nat
  last : Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  first : Nat → Labels
  ordinary : Nat → Nat → Labels
  wild : Nat → Nat
  counts : Nat → Nat → Counts
  lanes : Nat → Bool → Lanes
  tail : Nat → Nat → Nat → Nat

namespace JointStrip

def stock (d : JointStrip) (b : Nat) : Nat → Nat → Nat :=
  if b = 1 then fun g j => if j < 4 then d.base 5 g j else d.slots (16*g+(j-4)/4)
  else fun g j => if j < 4 then d.base (6-b) g j else
    if g < 6 ∧ j < 68 then d.tag (6-b) (64*g+(j-4)) else 0

def ticket (d : JointStrip) (b : Nat) : Nat → Nat → Nat :=
  if b = 1 then fun g j =>
    if j < 4 ∨ (j-4)%4 = 0 then d.stock 1 g j else d.extra (8*g+2*((j-4)/16)+(j-4)/4%4)
  else d.stock b

def inputs (d : JointStrip) (k : Nat) : StripInputs where
  ordinary := d.ordinary
  wild := d.wild
  first := d.first
  counts := d.counts
  menu := d.ticket
  lanes := fun b n e => ticketCell (d.lanes b false n e) (d.tail b n e) (k+n)

def check (d : JointStrip) (q : Nat) (i : Fin 3) (k : Nat) (s : Strips) :=
  ((List.range (q+1-k)).all fun x =>
    liveFullFixed (fixedWidth i) q k x (d.base 0) d.last (d.tag 0) d.base d.stock
      (fun b => d.counts b x) d.lanes d.tag d.slots d.extra d.hits) &&
  checkStrips q i k (d.inputs k) s

#print axioms check
end JointStrip
end Uniform2754.LightNumericBill
