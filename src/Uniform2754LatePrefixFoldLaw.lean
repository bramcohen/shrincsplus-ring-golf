import Uniform2754LatePrefixFold
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

/-! State aggregation preserves every linear valuation. A per-state
one-step inequality suffices for the complete forward computation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix

def value (f : State → ℚ) (l : Layer) : ℚ :=
  (l.map fun v => (v.2 : ℚ) * f v.1).sum

theorem value_cons (f : State → ℚ) (v : State × Nat) (l : Layer) :
    value f (v :: l) = v.2 * f v.1 + value f l := by
  simp [value]

theorem value_combine (f : State → ℚ) (l : Layer) (v : State × Nat) :
    value f (combine l v) = v.2 * f v.1 + value f l := by
  cases l with
  | nil => rfl
  | cons u l =>
    obtain ⟨s,w⟩ := u
    rw [combine]
    split
    · rename_i e
      rw [value_cons, value_cons]
      simp only [Nat.cast_add, e]
      ring
    · exact value_cons _ _ _

theorem value_fold (f : State → ℚ) (l acc : Layer) :
    value f (l.foldl combine acc) = value f l + value f acc := by
  induction l generalizing acc with
  | nil => simp [value]
  | cons v l ih =>
    rw [List.foldl_cons, ih, value_combine, value_cons]
    ring

theorem value_collect (f : State → ℚ) (l : Layer) :
    value f (collect l) = value f l := by
  unfold collect
  rw [value_fold, show value f [] = 0 from rfl, add_zero]
  exact ((List.mergeSort_perm _ _).map (fun v : State × Nat => (v.2 : ℚ) * f v.1)).sum_eq

theorem value_edges {f g : State → ℚ} {step : State × Nat → Layer}
    (l : Layer) (bound : ∀ v ∈ l, v.2 * f v.1 ≤ value g (step v)) :
    value f l ≤ value g (l.flatMap step) := by
  induction l with
  | nil => exact le_rfl
  | cons v l ih =>
    rw [value_cons, List.flatMap_cons]
    have plus (a b : Layer) : value g (a ++ b) = value g a + value g b := by
      simp [value]
    rw [plus]
    exact add_le_add (bound v (by simp)) (ih fun u h => bound u (List.mem_cons_of_mem _ h))

def terminal (r : Row) (a h m : Nat) (s : State) : ℚ :=
  if compatible r s a h m then 1 else 0

theorem value_terminal (r : Row) (a h m : Nat) (l : Layer) (z : Nat) :
    ((l.foldl (fun acc v => if compatible r v.1 a h m then acc+v.2 else acc) z : Nat) : ℚ) =
      z + value (terminal r a h m) l := by
  induction l generalizing z with
  | nil => simp [value]
  | cons v l ih =>
    rw [List.foldl_cons, ih, value_cons]
    by_cases e : compatible r v.1 a h m <;> simp [terminal,e,add_assoc]

theorem forward (price : Price) (r : Row) (a h m : Nat) (f : Nat → State → ℚ)
    (last : f (r.last+1) = terminal r a h m)
    (step : ∀ t ≤ r.last, ∀ v ∈ layers price r t,
      v.2 * f t v.1 ≤ value (f (t+1)) (edges price r t v)) :
    value (f 0) (initial r) ≤ (numerator price r a h m : ℚ) := by
  have go (t : Nat) (le : t ≤ r.last+1) :
      value (f 0) (initial r) ≤ value (f t) (layers price r t) := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      rw [layers, value_collect]
      exact (ih (by omega)).trans (value_edges _ (step t (by omega)))
  have endBound := go (r.last+1) le_rfl
  rw [last] at endBound
  unfold numerator
  rw [value_terminal, Nat.cast_zero, zero_add]
  exact endBound

#print axioms forward
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
