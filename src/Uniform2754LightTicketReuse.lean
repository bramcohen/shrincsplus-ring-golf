import Uniform2754LightTicketTail

/-! UNTESTED. Reuse all high output cells and both high tag columns.
The six remaining positions are five zeros and one terminal value. -/
namespace Uniform2754.LightMatrixBank
open Uniform2754.LightKernelWords Uniform2754.LightCost

theorem ticket_reuse (M : Bank) (p : Nat → Nat → Nat) (k n e g d : Nat)
    (live : ¬ (g < 3 ∧ d < 2)) :
    cell (ticket M) p k n e g d = cell (continuation M false) p k n e g d := by
  by_cases high : 3 ≤ g
  · simp [cell, high, ticket_slot]
  · have large : ¬ d < 2 := by omega
    have ne : d ≠ 0 := by omega
    unfold cell
    apply congrArg (fun f => sumTo f (k+n+1))
    funext s
    by_cases hd : d < 4 <;> simp [hit, ne, hd, ticket_slot, large]

def ticketCell (v : Nat → Nat → Nat) (tail c g d : Nat) :=
  if g < 3 ∧ d < 2 then
    if min c 2 = g ∧ d = 0 then tail else 0
  else v g d

theorem ticketCell_eq (M : Bank) (p : Nat → Nat → Nat) (k n e g d : Nat) :
    ticketCell (cell (continuation M false) p k n e)
        (ticketTail M p k n e (min (k+n) 2)) (k+n) g d =
      cell (ticket M) p k n e g d := by
  unfold ticketCell
  split
  · rename_i low
    rw [ticket_low M p k n e g d low.1 low.2]
    split
    · rename_i h
      rw [h.1]
    · rfl
  · rename_i live
    exact (ticket_reuse M p k n e g d live).symm

#print axioms ticketCell_eq
end Uniform2754.LightMatrixBank
