import Uniform2754HighSourceOrderedEventOrdSourceContact
import Uniform2754HighSourceOrderedEventOrdSourceChance
import Uniform2754HighSourceOrderedEventOrdSourceLast
import Uniform2754HighSourceOrderedEventOrdSourceBudget

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096


namespace Packed.Markers.Source
open Reentry.Ordinary2754.Triple

/-- Distinct-parent contact. Arrival fixes the marker's next direction.
Resolving the sibling requires only an available edge. -/
def crossing (p : Contacts.Path) (t : ℕ) (y : Fin 2049) (target : Bool)
    (arrive : Bool) : Prop :=
  p.site t ≠ y ∧ ∃ b, step (p.site t) b = step y target ∧ (arrive = true → b = p.dir t)

theorem crossing_bound (u : Fin 3) {f : FrameOf} {t d k x z : ℕ} {y : Fin 2049}
    (H : Ticket → Prop)
    (start : ∀ r, H r → f.atSite d ((Event.path u r).site (t+d)) x)
    (hy : f.atSite (d+k) y z) (c arrive : Bool)
    (hi : t+d+(k+arrive.toNat) ≤ 46)
    (stable : ∀ r, H r → ∀ b : Bits (k+arrive.toNat), H (Wide.replace r (t+d) b)) :
    probability (fun r => H r ∧ crossing (Event.path u r) (t+d+k) y
      (f.turnBit (if arrive then c else !c)) arrive) ≤
    probability H * likelihood (2*z+c.toNat) x k arrive := by
  unfold likelihood
  refine image_bound u hi H _ _ (fun r => encode k (turned f (Event.path u r) (t+d) k))
    stable ?_ ?_
  · rintro r hr ⟨hne,b,he,_⟩
    exact contact_mem (start r hr) hy c b arrive hne he
  rintro r s _ ⟨hn,b,hb,hb'⟩ _ ⟨hm,e,he,he'⟩ hh
  refine read_inj f _ _ _ _ arrive hh ?_
  intro ha
  exact (hb' ha).symm.trans ((opposite hn hb).trans ((opposite hm he).symm.trans (he' ha)))

#print axioms crossing_bound
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
