import Uniform2752ReaderLinks

/-! A saved read forces its next first occurrence. This suffices to
derive disjointness of the chosen predecessors even when many chains
can reach the same last address. Distance one is the nearest read. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open Function
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

structure Forward (k : ℕ → ℕ) (n : ℕ) where
  next : ℕ → ℕ
  link : ∀ i, Fin (k i - 1) → ℕ
  earlier : ∀ i < n, ∀ t : Fin (k i - 1), link i t < i
  finish : ∀ i < n, ∀ t : Fin (k i - 1), next^[t.val+1] (link i t) = i
  saved : ∀ i < n, ∀ t : Fin (k i - 1), ∀ r ≤ t.val, k (next^[r] (link i t)) = 0

namespace Forward
variable {k : ℕ → ℕ} {n : ℕ} (f : Forward k n)

theorem prior (i : ℕ) (hi : i < n) (t : Fin (k i - 1)) :
    f.link i t < i ∧ k (f.link i t) = 0 :=
  ⟨f.earlier i hi t, f.saved i hi t 0 (Nat.zero_le _)⟩

private theorem distance (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n)
    (t : Fin (k i - 1)) (u : Fin (k j - 1)) (e : f.link i t = f.link j u) :
    u.val ≤ t.val := by
  by_contra! h
  have z := f.saved j hj u (t.val+1) h
  rw [← e, f.finish i hi t] at z
  omega

theorem unique (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n)
    (t : Fin (k i - 1)) (u : Fin (k j - 1)) (e : f.link i t = f.link j u) :
    i = j ∧ t.val = u.val := by
  have d := le_antisymm (f.distance j hj i hi u t e.symm) (f.distance i hi j hj t u e)
  have eq := f.finish i hi t
  rw [d, e, f.finish j hj u] at eq
  exact ⟨eq.symm, d⟩

include f in
theorem budget : ∀ r ≤ n, (∑ i ∈ Finset.range r, k i) ≤ r :=
  prefix_of_links k n f.link f.prior f.unique

/-- Ordered first occurrences for the two physical terminal families.
The same next-index function is used on both sides of every link. -/
def Ordered (k : ℕ → ℕ) (n : ℕ) (step : ℕ → ℕ) : Prop :=
  ∀ i < n, k i ≤ 1 ∨
    (k i = 2 ∧ ∃ j < i, k j = 0 ∧ step j = i) ∨
    (k i = 3 ∧ ∃ j < i, k j = 0 ∧ step j = i ∧ ∃ l < j, k l = 0 ∧ step l = j)

variable {step : ℕ → ℕ}

private theorem predecessor (h : Ordered k n step) (i : ℕ) (t : Fin (k i - 1)) :
    ∃ j, i < n → j < i ∧ step^[t.val+1] j = i ∧ ∀ r ≤ t.val, k (step^[r] j) = 0 := by
  by_cases hi : i < n
  · have near (j : ℕ) (lt : j < i) (z : k j = 0) (e : step j = i) (d : t.val = 0) :
        j < i ∧ step^[t.val+1] j = i ∧ ∀ r ≤ t.val, k (step^[r] j) = 0 := by
      rw [d]
      refine ⟨lt, e, fun r hr => ?_⟩
      rw [show r = 0 by omega]
      exact z
    have ht := t.isLt
    rcases h i hi with h1 | ⟨h2,j,lt,z,e⟩ | ⟨h3,j,lt,z,e,l,lt',z',e'⟩
    · omega
    · exact ⟨j, fun _ => near j lt z e (by omega)⟩
    · by_cases d : t.val = 0
      · exact ⟨j, fun _ => near j lt z e d⟩
      refine ⟨l, fun _ => ⟨lt'.trans lt, ?_, ?_⟩⟩
      · rw [show t.val = 1 by omega]
        exact (congrArg step e').trans e
      · intro r hr
        rcases show r = 0 ∨ r = 1 by omega with rfl | rfl
        · exact z'
        · exact (congrArg k e').trans z
  exact ⟨0, fun h' => (hi h').elim⟩

def ofOrdered (h : Ordered k n step) : Forward k n where
  next := step
  link i t := (predecessor h i t).choose
  earlier i hi t := ((predecessor h i t).choose_spec hi).1
  finish i hi t := ((predecessor h i t).choose_spec hi).2.1
  saved i hi t := ((predecessor h i t).choose_spec hi).2.2

end Forward
end
end Uniform2754.Compiler.Tape.ReaderService
