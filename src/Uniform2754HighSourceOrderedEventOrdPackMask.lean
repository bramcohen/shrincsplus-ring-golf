import Uniform2754HighSourceOrderedEventOrdPackProfile

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Raw

def code (S : Res) :=
  (S 0).toNat + 2*(S 1).toNat + 4*(S 2).toNat + 8*(S 3).toNat

theorem marked_code (S : Res) (d : Fin 4) : marked (code S) d.val = S d := by
  have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by fin_cases d <;> decide
  rcases h with rfl|rfl|rfl|rfl <;> unfold code <;>
    cases S 0 <;> cases S 1 <;> cases S 2 <;> cases S 3 <;> decide

theorem profile (k : Fin 3) (b : Fin 11) (p : Phase) (S : Res) :
    Profile k b p S (marked (code S))
      (rest (skip k b) (phaseCode p) (code S)) (entry (skip k b)) :=
  profile_of_mask k b p S (code S) (marked_code S)

#print axioms profile
end Packed.Raw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
