/- Reusable range certificates. A row check over [j, j+d) is split into consecutive
   pieces, each proved in its own declaration or module, and composed without
   re-evaluating any row. No imports, so every piece shares only the data it checks. -/
namespace Uniform2753.Ranges

/-- Every row in [j, j+d) passes `f`, decided by bounded quantification. -/
def rangeAll (f : Nat → Bool) (j d : Nat) : Bool := decide (∀ t < d, f (j+t) = true)

/-- The same check as a closed structural recursion: one row per step, no quantifier. -/
def allFrom (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | j, d+1 => f j && allFrom f (j+1) d

theorem rangeAll_iff {f : Nat → Bool} {j d : Nat} :
    rangeAll f j d = true ↔ ∀ t < d, f (j+t) = true := by
  simp only [rangeAll, decide_eq_true_eq]

theorem allFrom_iff {f : Nat → Bool} : ∀ {j d : Nat},
    allFrom f j d = true ↔ ∀ t < d, f (j+t) = true
  | j, 0 => by simp [allFrom]
  | j, d+1 => by
    rw [allFrom, Bool.and_eq_true, allFrom_iff]
    constructor
    · rintro ⟨h0, h⟩ t ht
      cases t with
      | zero => simpa using h0
      | succ t => simpa [Nat.add_assoc, Nat.add_comm 1 t] using h t (by omega)
    · intro h
      exact ⟨by simpa using h 0 (by omega),
        fun t ht => by simpa [Nat.add_assoc, Nat.add_comm 1 t] using h (t+1) (by omega)⟩

theorem allFrom_eq_rangeAll (f : Nat → Bool) (j d : Nat) : allFrom f j d = rangeAll f j d := by
  apply Bool.eq_iff_iff.mpr
  rw [allFrom_iff, rangeAll_iff]

theorem rangeAll_zero (f : Nat → Bool) (j : Nat) : rangeAll f j 0 = true :=
  rangeAll_iff.mpr fun _ h => absurd h (Nat.not_lt_zero _)

theorem rangeAll_glue {f : Nat → Bool} {j d e : Nat}
    (a : rangeAll f j d = true) (c : rangeAll f (j+d) e = true) :
    rangeAll f j (d+e) = true := by
  rw [rangeAll_iff] at *
  intro t ht
  by_cases h : t < d
  · exact a t h
  · have := c (t-d) (by omega)
    rwa [show j+d+(t-d) = j+t by omega] at this

/-- Consecutive pieces of lengths `ds` starting at `j`, each certified by `R`. -/
def Pieces (R : Nat → Nat → Bool) : Nat → List Nat → Prop
  | _, [] => True
  | j, d :: ds => R j d = true ∧ Pieces R (j+d) ds

/-- Composition for any range predicate with an empty range and a glue rule. -/
theorem compose {R : Nat → Nat → Bool} (zero : ∀ j, R j 0 = true)
    (glue : ∀ {j d e}, R j d = true → R (j+d) e = true → R j (d+e) = true) :
    ∀ {j : Nat} (ds : List Nat), Pieces R j ds → R j ds.sum = true
  | j, [], _ => zero j
  | _, _ :: ds, ⟨h, t⟩ => by
    rw [List.sum_cons]
    exact glue h (compose zero glue ds t)

theorem rangeAll_pieces {f : Nat → Bool} {j : Nat} (ds : List Nat)
    (h : Pieces (rangeAll f) j ds) : rangeAll f j ds.sum = true :=
  compose (rangeAll_zero f) rangeAll_glue ds h

/-- Pieces may be certified with either checker, row by row equal. -/
theorem pieces_allFrom {f : Nat → Bool} : ∀ {j : Nat} (ds : List Nat),
    Pieces (allFrom f) j ds → Pieces (rangeAll f) j ds
  | _, [], _ => trivial
  | j, d :: ds, ⟨h, t⟩ => ⟨(allFrom_eq_rangeAll f j d) ▸ h, pieces_allFrom ds t⟩

#print axioms compose
#print axioms rangeAll_pieces
#print axioms pieces_allFrom
end Uniform2753.Ranges
