import ReaderMeasurePairing2752

/-! Complete a partial placement using only the finite union of free sets.
See ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure.Pairing
open ShrincsGolf Alias29.Shortage
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {S A J : Type}

def Single (f : S → Option Query) :=
  ∀ a b q, f a = some q → f b = some q → a = b

def invert (f : S → Option Query) (q : Query) : Option S :=
  if h : ∃ a, f a = some q then some h.choose else none

def ofSingle (f : S → Option Query) (h : Single f) : Pairing S where
  send := f
  slot := invert f
  inverse a q := by
    unfold invert
    split
    next e =>
      rw [Option.some.injEq]
      exact ⟨fun k => h _ _ q e.choose_spec k,fun he => (congrArg f he.symm).trans e.choose_spec⟩
    next e => simp [show f a ≠ some q from fun k => e ⟨a,k⟩]

variable (U N : Finset Query) (f : A → Option Query)

def spareAt (q : Query) := q ∈ N ∧ ¬ ∃ a, f a = some q

def padded : (A ⊕ (J ⊕ ↥U)) → Option Query
  | .inl a => f a
  | .inr (.inl _) => none
  | .inr (.inr q) => if spareAt N f q.val then some q.val else none

theorem spare_iff (u : U) (q : Query) :
    padded (J := J) U N f (.inr (.inr u)) = some q ↔ spareAt N f u.val ∧ u.val = q := by
  by_cases e : spareAt N f u.val <;> simp [padded,e]

theorem padded_single (h : Single f) : Single (padded (J := J) U N f) := by
  intro a b q ha hb
  rcases a with a | (j | u) <;> rcases b with b | (k | v) <;>
    try first | exact nomatch (show none = some q from ha) | exact nomatch (show none = some q from hb)
  · exact congrArg Sum.inl (h _ _ _ ha hb)
  · have e := (spare_iff U N f v q).mp hb
    exact (e.1.2 ⟨a,ha.trans (congrArg some e.2.symm)⟩).elim
  · have e := (spare_iff U N f u q).mp ha
    exact (e.1.2 ⟨b,hb.trans (congrArg some e.2.symm)⟩).elim
  · have e := (spare_iff U N f u q).mp ha
    have k := (spare_iff U N f v q).mp hb
    exact congrArg Sum.inr (congrArg Sum.inr (Subtype.ext (e.2.trans k.2.symm)))

def complete (h : Single f) : Pairing (A ⊕ (J ⊕ ↥U)) :=
  ofSingle _ (padded_single U N f h)

#print axioms ofSingle
#print axioms spare_iff
#print axioms padded_single
#print axioms complete
end
end Uniform2752.Reader.Prep.Measure.Pairing
