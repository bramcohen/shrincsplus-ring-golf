import Uniform2754HighSourceOrderedEventOrdProbeRecur

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (a : ℕ) (pat : Pat) (p : Phase)

theorem cost_add (F G : Pay) (n : ℕ) :
    ∀ m c, cost k a pat p (fun o => F o + G o) n m c =
      cost k a pat p F n m c + cost k a pat p G n m c := by
  induction n with
  | zero => intro m c; cases p <;> rfl
  | succ n ih =>
    intro m c
    rw [cost_step,cost_step k a pat p F,cost_step k a pat p G]
    simp only [ih,offFormula]
    split_ifs <;> ring

theorem ref_add (i : Helper) (F G : Pay) :
    refValue k a p i (fun o => F o + G o) = refValue k a p i F + refValue k a p i G := by
  have h := cost_add k a i.pattern p F G 4 (fun _ => false) i.companion
  cases p <;> exact h

#print axioms ref_add
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
