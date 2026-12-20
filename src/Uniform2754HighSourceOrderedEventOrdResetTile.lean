import Uniform2754HighSourceOrderedEventOrdResetBoundary
import Uniform2754HighSourceOrderedEventOrdResetInterior
import Uniform2754HighSourceOrderedEventOrdResetPosition

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Reset
variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

/-- At most twelve dates from the specified marker site, counting the
first turn separately when the marker already shares a child. -/
theorem tile {t j d : ℕ} {v : ℤ} (hd : d ≤ 6) (hl : 0 ≤ v) (hv : v ≤ 2^d)
    (hu : j+1+d+12 ≤ t) (ht : t < 46) (ho : ¬onS k x z t) :
    Charges k x (sameLog k x (occupied k x j (d,v)) z t) t
      (if Event.width k * 2^t ≤ 1024 then 0 else 1/2048) := by
  have hr := pin k x j (d,v) (by dsimp; omega)
  obtain ⟨e,he,hq⟩ := position k x j d v hd hl hv
  by_cases hb : e = 1024 ∨ e = -1024
  · apply edge_rate k x _ z hr hu ht _ ho
    intro y hy
    obtain ⟨q,h⟩ := hq y hy
    exact ⟨q,by dsimp at *; omega⟩
  apply rejoin k x _ z hr (by dsimp; omega) ht _ ho
  intro y hy
  obtain ⟨q,h⟩ := hq y hy
  exact interior_quiet k x y ⟨e,q,h,by omega⟩

#print axioms tile
end Reset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
