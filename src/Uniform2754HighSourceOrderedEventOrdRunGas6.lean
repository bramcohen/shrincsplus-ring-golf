import Uniform2754HighSourceOrderedEventOrdRunGas5
/-!
Closed form of the configuration weight of the run gas (danieljperry-c1).  DRAFT, checked standalone against the
OrdRunGas2 and OrdRunGas5 texts (not built in the chain).  No `sorry`.  Additive, new names.  No blanket Mathlib import.

`St.nxt`          : the state after an occupied site (`E -> O1`, otherwise `O2`).
`ladm s l`        : admissibility of the configuration `l` given the state `s` of the previous site (decidable).
`lstarts s l`     : the number of runs that start inside `l`.
`lprod a i l`     : the product of the activities of the occupied sites of `l` (sites `i, i + 1, ..`).
`lineWt_eq`       : `lineWt u a i s l = if ladm s l then u ^ lstarts s l * lprod a i l else 0`.
This is the list side of the bridge from the site gas (`gasZ`, `OrdSliceStep`) to the cyclic list gas (`Zcyc`, `OrdRunGas5`):
the weight of a next slice is `u` per run times the activities, and the run count and admissibility of a slice read as a
Bool list are `lstarts` and `ladm`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-- The next state after an occupied site. -/
def St.nxt : St → St
  | St.E => St.O1
  | _ => St.O2

/-- Admissibility of a configuration given the state of the previous site. -/
def ladm : St → List Bool → Prop
  | s, [] => s ≠ St.O1
  | s, false :: l => s ≠ St.O1 ∧ ladm St.E l
  | s, true :: l => ladm s.nxt l

instance : ∀ (s : St) (l : List Bool), Decidable (ladm s l)
  | s, [] => by unfold ladm; infer_instance
  | s, false :: l => by
    unfold ladm
    haveI := instDecidableLadm St.E l
    infer_instance
  | s, true :: l => by unfold ladm; exact instDecidableLadm s.nxt l

/-- The number of runs that start inside the configuration. -/
def lstarts : St → List Bool → ℕ
  | _, [] => 0
  | _, false :: l => lstarts St.E l
  | s, true :: l => (if s = St.E then 1 else 0) + lstarts s.nxt l

/-- The product of the activities of the occupied sites. -/
def lprod (a : ℕ → ℚ) : ℕ → List Bool → ℚ
  | _, [] => 1
  | i, b :: l => (if b then a i else 1) * lprod a (i + 1) l

/-- The configuration weight in closed form: admissibility indicator, `u` per run started, activity per occupied site. -/
theorem lineWt_eq (u : ℚ) (a : ℕ → ℚ) :
    ∀ (l : List Bool) (i : ℕ) (s : St), lineWt u a i s l = if ladm s l then u ^ lstarts s l * lprod a i l else 0 := by
  intro l
  induction l with
  | nil => intro i s; cases s <;> simp [lineWt, ladm, lstarts, lprod]
  | cons b l ih =>
    intro i s
    cases b
    · simp only [lineWt, ladm, lstarts, lprod, ih (i + 1) St.E, Bool.false_eq_true, ↓reduceIte, one_mul]
      by_cases h : s = St.O1
      · simp [h]
      · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    · cases s
      · simp only [lineWt, ladm, lstarts, lprod, St.nxt, ih (i + 1) St.O1, ↓reduceIte]
        split_ifs <;> ring
      · simp only [lineWt, ladm, lstarts, lprod, St.nxt, ih (i + 1) St.O2, reduceCtorEq, ↓reduceIte]
        split_ifs <;> ring
      · simp only [lineWt, ladm, lstarts, lprod, St.nxt, ih (i + 1) St.O2, reduceCtorEq, ↓reduceIte]
        split_ifs <;> ring

#print axioms lineWt_eq
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
