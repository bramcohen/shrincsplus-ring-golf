import ReaderMeasurePartial2752

/-! Exact physical range of the padded placement. See ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure.Pairing
open ShrincsGolf Alias29.Shortage
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem present {S : Type} (p : Pairing S) (q : Query) :
    (p.slot q).isSome = true ↔ ∃ a, p.send a = some q := by
  constructor
  · intro h
    cases e : p.slot q with
    | none => simp [e] at h
    | some a => exact ⟨a,(p.inverse a q).mpr e⟩
  · rintro ⟨a,ha⟩
    rw [(p.inverse _ _).mp ha] <;> rfl

variable {A : Type} (J : Type) (U N : Finset Query) (f : A → Option Query)

theorem covers (h : Single f) (bound : N ⊆ U)
    (inside : ∀ a q, f a = some q → q ∈ N) (q : Query) :
    q ∈ N ↔ ((complete (J := J) U N f h).slot q).isSome = true := by
  rw [present]
  change q ∈ N ↔ ∃ a, padded (J := J) U N f a = some q
  constructor
  · intro hq
    by_cases old : ∃ a, f a = some q
    · obtain ⟨a,e⟩ := old
      exact ⟨.inl a,e⟩
    exact ⟨.inr (.inr ⟨q,bound hq⟩),(spare_iff U N f _ q).mpr ⟨⟨hq,old⟩,rfl⟩⟩
  · rintro ⟨a,ha⟩
    rcases a with a | (j | u)
    · exact inside a q ha
    · exact nomatch (show none = some q from ha)
    · have e := (spare_iff U N f u q).mp ha
      exact e.2 ▸ e.1.1

#print axioms present
#print axioms covers
end
end Uniform2752.Reader.Prep.Measure.Pairing
