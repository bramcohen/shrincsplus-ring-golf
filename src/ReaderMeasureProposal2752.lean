import ReaderMeasurePartial2752

/-! Filter proposals to unread, unique, free correspondences.
See ReaderMeasureSpace2752, Producing a stable placement by replay. -/
namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

structure Proposal (D : Finset Query) where
  free : Finset Query
  propose : ↥D → Option Query

namespace Proposal
variable {D : Finset Query} (p : Proposal D) (qs : List Query)

def Accept (d : D) (q : Query) :=
  p.propose d = some q ∧ d.val ∉ qs ∧ q ∈ p.free ∧
    ∀ c, p.propose c = some q → c = d

def send (d : D) : Option Query :=
  if h : ∃ q, p.Accept qs d q then some h.choose else none

theorem accepted (d : D) (q : Query) : p.send qs d = some q ↔ p.Accept qs d q := by
  unfold send
  split
  next h =>
    rw [Option.some.injEq]
    constructor
    · intro e
      exact e ▸ h.choose_spec
    · intro e
      exact Option.some.inj (h.choose_spec.1.symm.trans e.1)
  next h => simp [show ¬ p.Accept qs d q from fun e => h ⟨q,e⟩]

theorem single : Pairing.Single (p.send qs) := by
  intro a b q ha hb
  exact ((p.accepted qs b q).mp hb).2.2.2 a ((p.accepted qs a q).mp ha).1

theorem observed (d : D) (h : d.val ∈ qs) : p.send qs d = none := by
  cases e : p.send qs d with
  | none => rfl
  | some q => exact (((p.accepted qs d q).mp e).2.1 h).elim

#print axioms accepted
#print axioms single
#print axioms observed
end Proposal
end
end Uniform2752.Reader.Prep.Measure
