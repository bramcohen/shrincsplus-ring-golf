import Uniform2754HighSourceOrderedEventOrdPositiveHistory

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (r s : ℕ)

theorem reset_gap (ho : ∀ y, H y → ¬onS k x y r)
    {y : Ticket} (h : resolved k x H r s y) {d : ℕ} (hd : r < d) :
    gap k x y d (d + 1 - s) := by
  obtain ⟨hy,hr,hs⟩ := h
  have hg := gap_for k x y (resolve_gap k x y r (ho y hy) hr) (d-(r+1))
  rw [show r + 1 + (d - (r+1)) = d by omega] at hg
  have he : (if Event.digits x r ≤ Event.digits y r then 2 else 1) + (d-(r+1)) =
      d + 1 - s := by rw [hs]; split <;> omega
  rwa [he] at hg

theorem reset_off (ho : ∀ y, H y → ¬onS k x y r)
    (y : Ticket) (h : resolved k x H r s y) :
    ¬onS k x y (s+10) := by
  have hs := h.2.2
  have hu : r < s+10 := by split at hs <;> omega
  exact gap_off k x y (reset_gap k x H r s ho h hu) (by omega)

theorem reset_inert (ho : ∀ y, H y → ¬onS k x y r)
    {y : Ticket} (h : resolved k x H r s y) {d : ℕ} (hd : r < d) (hu : d < s+10) :
    ¬resolves k x y d ∧ ¬onS k x y (d+1) :=
  ⟨gap_miss k x y (reset_gap k x H r s ho h hd) (by omega),
   gap_off k x y (reset_gap k x H r s ho h (by omega : r < d+1)) (by omega)⟩

#print axioms reset_inert
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
