import Mathlib.Data.Nat.Basic

/-!
Each lane starts observed. It remains observed one step beyond every
centered observation, and a log can restart it after a gap. Removing a log
whose observation already follows from the previous date preserves the
whole set of observation dates and in particular its final element.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
variable {C L R : ℕ → Prop} {a r t j : ℕ}

def seen (C L : ℕ → Prop) : ℕ → Prop
  | 0 => True
  | u+1 => (seen C L u ∧ C u) ∨ L (u+1)

def live (C L : ℕ → Prop) (u : ℕ) := seen C L u ∧ C u

theorem seen_log (h : L t) : seen C L t := by
  cases t with
  | zero => trivial
  | succ u => exact .inr h

theorem seen_of_run (start : a = 0 ∨ L a) (le : a ≤ r)
    (run : ∀ u, a ≤ u → u < r → C u) : seen C L r := by
  induction r, le using Nat.le_induction with
  | base =>
    rcases start with rfl | h
    · trivial
    · exact seen_log h
  | succ u hu ih =>
    exact .inl ⟨ih fun v hv vb => run v hv (by omega), run u hu (by omega)⟩

theorem seen_congr (step : ∀ u, ¬ live C L u → (L (u+1) ↔ R (u+1))) (t : ℕ) :
    seen C L t ↔ seen C R t := by
  induction t with
  | zero => rfl
  | succ u ih =>
    rw [seen, seen, ←ih]
    by_cases h : live C L u
    · exact ⟨fun _ => .inl h, fun _ => .inl h⟩
    rw [step u h]

theorem last_seen (finish : r < j → ¬ C r) (bound : ∀ u, L u → u ≤ r)
    (up : t ≤ j) (obs : seen C L t) : t ≤ r := by
  induction t with
  | zero => omega
  | succ u ih =>
    rcases obs with ⟨h,c⟩ | h
    · have le := ih (by omega) h
      have ne : u ≠ r := by
        rintro rfl
        exact finish up c
      omega
    · exact bound _ h

theorem seen_frozen {B : ℕ → Prop}
    (finish : r < j → ¬ C r) (bound : ∀ u, L u → u ≤ r)
    (same : ∀ u ≤ r, C u ↔ B u) (up : t ≤ j) (obs : live C L t) :
    live B L t := by
  have tr := last_seen finish bound up obs.1
  refine ⟨?_, (same t tr).mp obs.2⟩
  have copy : ∀ u ≤ r, seen C L u → seen B L u := by
    intro u
    induction u with
    | zero => exact fun _ _ => trivial
    | succ v ih =>
      rintro hv (⟨h,c⟩ | h)
      · exact .inl ⟨ih (by omega) h, (same v (by omega)).mp c⟩
      · exact .inr h
  exact copy t tr obs.1

#print axioms seen_congr
#print axioms last_seen
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
