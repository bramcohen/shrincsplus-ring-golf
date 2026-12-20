import Uniform2754HighSourceOrderedEventOrdResetPosition
import Uniform2754HighSourceOrderedEventOrdResetNearby
import Uniform2754HighSourceOrderedEventOrdResetInterior

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Reset
variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

theorem region {j d : ℕ} {v : ℤ} (hd : d ≤ 6) (hl : 0 ≤ v) (hv : v ≤ 2^d) :
    (∀ y, occupied k x j (d,v) y → edge k x (j+1+d) y) ∨
    (∀ y, occupied k x j (d,v) y → interior k x (j+1+d) y) := by
  obtain ⟨e,he,hq⟩ := position k x j d v hd hl hv
  by_cases hb : e = 1024 ∨ e = -1024
  · left
    intro y hy
    obtain ⟨q,h⟩ := hq y hy
    exact ⟨q,by omega⟩
  right
  intro y hy
  obtain ⟨q,h⟩ := hq y hy
  exact ⟨e,q,h,by omega⟩

#print axioms region
end Reset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
