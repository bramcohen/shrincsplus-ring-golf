import Mathlib.Data.Finset.Basic

set_option autoImplicit false

/-!
# R1Splice: cursor induction for the retained sets N and D

Abstract finite core of the adaptive splice.  A cursor-driven process reads, at
each step, the one cell addressed by its current cursor; the retained cells
(the sets N and D) are the cells addressed so far.  If two cell assignments
agree on every cell the process addresses, then cursor, offers, mask and
retained sets agree at every step, so cells that are never addressed may be
replaced or swapped freely.
-/

namespace Uniform2754.R1Splice

/-- A cursor-driven process over cells indexed by `ℕ` with values in `α`:
the selection rule `sel` reads only the cursor, never other cells. -/
structure Proc (α S O M : Type) where
  init : S
  sel : S → ℕ
  next : S → α → S
  offer : S → α → O
  mask : S → α → M

namespace Proc

variable {α S O M : Type} (P : Proc α S O M)

/-- The cursor after `n` steps on the cell assignment `c`. -/
def run (c : ℕ → α) : ℕ → S
  | 0 => P.init
  | n + 1 => P.next (run c n) (c (P.sel (run c n)))

/-- Cell `p` is addressed at some step (the whole retained set). -/
def selected (c : ℕ → α) (p : ℕ) : Prop := ∃ k, P.sel (P.run c k) = p

/-- Cell `p` is retained within the first `n` steps (the sets N and D so far). -/
def retained (c : ℕ → α) (n p : ℕ) : Prop := ∃ k, k < n ∧ P.sel (P.run c k) = p

/-- Offer produced at step `n`. -/
def offerAt (c : ℕ → α) (n : ℕ) : O :=
  P.offer (P.run c n) (c (P.sel (P.run c n)))

/-- Mask value produced at step `n`. -/
def maskAt (c : ℕ → α) (n : ℕ) : M :=
  P.mask (P.run c n) (c (P.sel (P.run c n)))

/-- `c` and `d` agree on every cell that `c`'s run addresses. -/
def Agree (c d : ℕ → α) : Prop := ∀ p, P.selected c p → c p = d p

/-- "Induct over the drive from the initial cursor. The same next owner and
event are chosen at equal cursors": the cursors agree at every step. -/
theorem run_eq {c d : ℕ → α} (h : P.Agree c d) (n : ℕ) : P.run c n = P.run d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : c (P.sel (P.run c n)) = d (P.sel (P.run c n)) := h _ ⟨n, rfl⟩
    show P.next (P.run c n) (c (P.sel (P.run c n)))
        = P.next (P.run d n) (d (P.sel (P.run d n)))
    rw [h1, ih]

/-- The value read at each step is the same. -/
theorem read_eq {c d : ℕ → α} (h : P.Agree c d) (n : ℕ) :
    c (P.sel (P.run c n)) = d (P.sel (P.run d n)) := by
  rw [← P.run_eq h n]
  exact h _ ⟨n, rfl⟩

/-- "Stability of the retained N, D jointly": the retained sets agree at
every step. -/
theorem retained_eq {c d : ℕ → α} (h : P.Agree c d) (n p : ℕ) :
    P.retained c n p ↔ P.retained d n p := by
  constructor
  · rintro ⟨k, hk, e⟩
    exact ⟨k, hk, by rw [← P.run_eq h k]; exact e⟩
  · rintro ⟨k, hk, e⟩
    exact ⟨k, hk, by rw [P.run_eq h k]; exact e⟩

/-- "The complete order, delivered values, winner and D are unchanged": the
offers and the mask agree at every step. -/
theorem outputs_eq {c d : ℕ → α} (h : P.Agree c d) (n : ℕ) :
    P.offerAt c n = P.offerAt d n ∧ P.maskAt c n = P.maskAt d n := by
  unfold offerAt maskAt
  rw [← P.run_eq h n]
  exact ⟨by rw [h _ ⟨n, rfl⟩], by rw [h _ ⟨n, rfl⟩]⟩

open Classical in
/-- Keep `c` on the addressed cells and replace the rest by `e` ("at all
remaining local cells replace B by a fresh independent table Z"). -/
noncomputable def splice (c e : ℕ → α) : ℕ → α :=
  fun p => if P.selected c p then c p else e p

/-- Replacing the unaddressed cells preserves cursor, offers, mask and retained
sets (by `run_eq`, `outputs_eq`, `retained_eq`). -/
theorem splice_agree (c e : ℕ → α) : P.Agree c (P.splice c e) := by
  intro p hp
  unfold splice
  rw [if_pos hp]

/-- "Swapping unused active local cells preserves selected cells, cursor,
offers and mask": exchanging two never-addressed cells is an `Agree` move. -/
theorem swap_agree (c : ℕ → α) (i j : ℕ) (hi : ¬ P.selected c i)
    (hj : ¬ P.selected c j) :
    P.Agree c (fun p => if p = i then c j else if p = j then c i else c p) := by
  intro p hp
  have hpi : p ≠ i := by
    rintro rfl
    exact hi hp
  have hpj : p ≠ j := by
    rintro rfl
    exact hj hp
  simp [hpi, hpj]

end Proc

end Uniform2754.R1Splice
