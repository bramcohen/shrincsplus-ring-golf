import Uniform2754HighSourceOrderedEventOrdSourcePinned
import Uniform2754HighSourceOrderedEventCompanion

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def offEvent (u : Fin 3) (r : Ticket) (t : ℕ) (arrive : Bool) (s : Ticket) : Prop :=
  (Event.path u s).site t ≠ (Event.path u r).site t ∧
    if arrive then (Event.path u s).site (t+1) = (Event.path u r).site (t+1)
    else EventObl.resolves u r s t

theorem off_reaches (u : Fin 3) (r : Ticket) (t : ℕ) (arrive : Bool) (s : Ticket)
    (h : offEvent u r t arrive s) : reaches u r t arrive s := by
  obtain ⟨hn,he⟩ := h
  refine ⟨hn,?_⟩
  cases arrive
  · change EventObl.resolves u r s t at he
    rcases he with h | ⟨h,_⟩
    · refine ⟨(Event.path u s).dir t,?_,by simp⟩
      rw [← (Event.path u s).follows t]
      exact h
    exact ⟨!(Event.path u s).dir t,h,by simp⟩
  refine ⟨(Event.path u s).dir t,?_,fun _ => rfl⟩
  change (Event.path u s).site (t+1) = (Event.path u r).site (t+1) at he
  rw [(Event.path u s).follows t,(Event.path u r).follows t] at he
  exact he

theorem off_bound (u : Fin 3) (r : Ticket) (j d x k : ℕ) (arrive : Bool)
    (hi : j+1+d+(k+arrive.toNat) ≤ 46) :
    probability (fun s => occupied u r j (d,x) s ∧ offEvent u r (j+1+d+k) arrive s) ≤
      probability (occupied u r j (d,x)) *
        likelihood (targetChild u r j (d+k)) (1024+x) k arrive := by
  apply le_trans _ (pinned u r j d x k arrive hi)
  exact probMono fun s hs => ⟨hs.1,off_reaches _ _ _ _ s hs.2⟩

#print axioms off_bound
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
