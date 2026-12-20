import Uniform2754HighSourceOrderedEventOrdLinkPay
import Uniform2754HighSourceOrderedEventOrdLinkLocal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (b : Fin 11) {n : ℕ} (z : Population n)

def observedBlock := outcomes k z.1 (4*b.val) z.2

def charge (R : Rule) := immediate R (observedBlock k b z)

def clipped (k : Fin 3) (t : ℕ) {n : ℕ} (z : Population n) :=
  min 16 (atCount k t z)

theorem exit_count :
    companions (observedBlock k b z) = atCount k (4*(b.val+1)) z := by
  rw [companion_count]
  unfold observedBlock outcomes atCount
  rw [List.map_ofFn,show 4*(b.val+1) = 4*b.val+4 by omega]
  rfl

theorem exit_pay (R : Rule) (tail : ℕ → ℚ) :
    evaluate k b (R.plan tail) z = charge k b z R * tail (clipped k (4*(b.val+1)) z) := by
  change (R.plan tail).pay (observedBlock k b z) = _
  rw [rule_pay,exit_count]
  rfl

#print axioms exit_pay
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
