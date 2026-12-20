import Uniform2754HighSourceOrderedEventOrdSourceOffsite

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def live (c : Code.Clock) (age : ℕ) (d : Fin 4) : Prop :=
  c.j < c.tick d.val ∧ age ≤ c.g d.val ∧
    (c.g d.val ≤ age+10 ∨ c.free d.val = true)

def gate (u : Fin 3) (r : Ticket) (c : Code.Clock) (age : ℕ)
    (arrive : Bool) (d : Fin 4) (s : Ticket) : Prop :=
  live c age d ∧ offEvent u r (c.tick d.val) arrive s

theorem gate_exposed (u : Fin 3) (r : Ticket) (c : Code.Clock) (age x : ℕ)
    (d : Fin 4) (ht : c.tick d.val < 46) :
    Exposed u (c.tick d.val+1)
      (fun s => occupied u r c.j (age,x) s ∧ gate u r c age true d s) := by
  rintro a ha n s b ⟨hp,hl,hn,he⟩
  have ho : c.j+1+age ≤ c.tick d.val := by
    unfold live Code.Clock.g at hl
    omega
  refine ⟨?_,hl,?_,?_⟩
  · unfold occupied
    dsimp only
    rw [Wide.start u s a b (ho.trans (by omega)) (by omega)]
    exact hp
  · rw [Wide.start u s a b (by omega : c.tick d.val ≤ a) ht.le]
    exact hn
  change (Event.path u (Wide.replace s a b)).site (c.tick d.val+1) = _
  rw [Wide.start u s a b ha ht]
  exact he

#print axioms gate_exposed
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
