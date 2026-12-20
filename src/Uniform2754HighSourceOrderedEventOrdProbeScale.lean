import Uniform2754HighSourceOrderedEventOrdProbeRecur

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (a : ℕ) (pat : Pat) (p : Phase)

theorem cost_scale (F : Pay) (b : ℚ) (n : ℕ) :
    ∀ m c, cost k a pat p (fun o => F o * b) n m c = cost k a pat p F n m c * b := by
  induction n with
  | zero => intro m c; cases p <;> rfl
  | succ n ih =>
    intro m c
    rw [cost_step,cost_step k a pat p F]
    simp only [ih,offFormula]
    split_ifs <;> ring

theorem ref_scale (i : Helper) (F : Pay) (b : ℚ) :
    refValue k a p i (fun o => F o * b) = refValue k a p i F * b := by
  have h := cost_scale k a i.pattern p F b 4 (fun _ => false) i.companion
  cases p <;> exact h

#print axioms ref_scale
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
