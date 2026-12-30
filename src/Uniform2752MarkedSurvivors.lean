import Uniform2752MarkedLabels

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

variable {q : ℕ}

def survivors (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 9) :=
  (centers k a r b 4).card

def departures (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 9) :=
  ∑ i ∈ range 4, (centers k a r b i \ centers k a r b (i+1)).card

theorem exit_balance (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 9) :
    entering (physical k q) a r b + arrivals (physical k q) a r b =
      survivors k a r b + departures k a r b := by
  rw [entering_eq,arrivals_eq]
  exact flow (centers k a r b) (central_run _ _ _) 4 le_rfl

theorem adjusted_eq (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 9) :
    adjusted k a r b (survivors k a r b) = departures k a r b -
      (if k.val = 0 ∧ b.val = 0 then 2 else 0) := by
  rw [adjusted,exit_balance,Nat.add_sub_cancel_left]

#print axioms adjusted_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
