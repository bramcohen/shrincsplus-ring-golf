import Uniform2754HighSourceOrderedEventOrdPremiumPartition
import Uniform2754HighSourceOrderedEventOrdPremiumHits

/-! Keep a helper's location only when it can supply an active child.
A helper that supplies neither child uses the common none outcome. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def touches (Z : Finset Site) (v : Site) : Finset Site :=
  (kids Z).filter fun c => ∃ d, step v d = c

def observe (k : Fin 3) (t : ℕ) (Z : Finset Site) (y : Ticket) : Option Site :=
  let v := (Event.path k y).site t
  if touches Z v = ∅ then none else some v

def reported (Z : Finset Site) (v : Option Site) := v.elim ∅ (touches Z)

theorem reported_observe (k : Fin 3) (t : ℕ) (Z : Finset Site) (y : Ticket) :
    reported Z (observe k t Z y) = supplied k t Z y := by
  change _ = touches Z ((Event.path k y).site t)
  unfold observe
  dsimp only
  split
  · rename_i h
    exact h.symm
  · rfl

#print axioms reported_observe
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
