import Uniform2754OrdinaryHistoryProbeValid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


variable (k : Fin 3) (j : ℕ) (r : Ticket) (D : Finset Atom)

def skipPairs (t : ℕ) (s : Site) := ∀ x,.pair t x ∈ D → ¬Pair s x

def safeTurn (t : ℕ) (s : Site) (u : Bool) (d : ℕ) :=
  skipPairs D t s ∧ (.turn t ∈ D →
    step s u ≠ Sibling (Event.path k r) t ∧
    (step s (!u) = Sibling (Event.path k r) t → d < Event.digits r t))

def endSafe (e : End) :=
  skipPairs D 44 e.x ∧ skipPairs D 45 e.mid ∧
    ∀ i,.last i ∈ D → ¬Masks.supplies e (Event.terminal k r) i

theorem turnIff (a : Ticket) (t : ℕ) :
    ¬directBit k r a t ↔
    step ((Event.path k a).site t) (Event.turn a t) ≠ Sibling (Event.path k r) t ∧
    (step ((Event.path k a).site t) (!(Event.turn a t)) = Sibling (Event.path k r) t →
      Event.digits a t < Event.digits r t) := by
  change ¬((∃ _ : Unit,(Event.path k a).site (t+1) = Sibling (Event.path k r) t) ∨
    ∃ _ : Unit,step ((Event.path k a).site t) (!(Event.turn a t)) = Sibling (Event.path k r) t ∧ Event.digits r t ≤ Event.digits a t) ↔ _
  rw [Path.follows]
  simp only [not_or,exists_const,not_and,not_le]
  <;> rfl

theorem endMid (a : Ticket) :
    (Event.terminal k a).mid = (Event.path k a).site 45 := ((Event.path k a).follows 44).symm

theorem rowIff (a : Ticket) (valid : ∀ z ∈ D,allowedAtom z) :
    (∀ z ∈ D,¬fires k j r a z) ↔
    (∀ t < 44,safeTurn k r D t ((Event.path k a).site t) (Event.turn a t) (Event.digits a t)) ∧
    endSafe k r D (Event.terminal k a) := by
  constructor
  · intro e
    refine ⟨fun t _ => ⟨fun x hx => e _ hx,fun h => (turnIff k r a t).mp (e _ h)⟩,
      fun x hx => e _ hx,?_,fun i hi => e _ hi⟩
    rw [endMid]
    exact fun x hx => e _ hx
  rintro ⟨old,l,m,h⟩ z hz
  have v := valid z hz
  cases z with
  | turn i => exact (turnIff k r a i).mpr ((old i v).2 hz)
  | last i => exact h i hz
  | cover => exact False.elim v
  | pair i x =>
    have t : i ≤ 45 := v
    rcases show i<44 ∨ i=44 ∨ i=45 by omega with d|rfl|rfl
    · exact (old i d).1 x hz
    · exact l x hz
    rw [endMid] at m
    exact m x hz

#print axioms rowIff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
