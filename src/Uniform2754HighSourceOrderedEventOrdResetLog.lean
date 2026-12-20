import Uniform2754HighSourceOrderedEventOrdActualRates
import Uniform2754HighSourceTriple

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Reset
variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

/-- Once the initial evidence has been exposed, the log retains that property. -/
theorem exposed {t : ℕ} (hr : Exposed k t H) (ht : t ≤ 46) :
    Exposed k t (sameLog k x H z t) := by
  have he := log_exposed k x (fun _ => True) z (fun _ _ _ => Iff.rfl) ht
  have eq : sameLog k x H z t = fun y => H y ∧ sameLog k x (fun _ => True) z t y := by
    funext y
    simp [sameLog]
  rw [eq]
  exact hr.both he

theorem pin (j : ℕ) (d : Cover.Tile) (ht : j+1+d.1 ≤ 46) :
    Exposed k (j+1+d.1) (occupied k x j d) := by
  intro a ha n y b hy
  unfold occupied
  rw [Wide.start k y a b ha ht]
  exact hy

#print axioms exposed
#print axioms pin
end Reset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
