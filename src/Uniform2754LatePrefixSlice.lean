import Uniform2754LatePrefixErase
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A chronological partition of the trace sum. Prefixes are represented
by a full trace whose entries beyond the current date are ignored. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
variable {n j t : ℕ} {a b : Trace n j}

def agrees (t : ℕ) (a b : Trace n j) := ∀ u : Fin j, u.val < t → a u = b u

theorem agrees.shorten (h : agrees t a b) {s : ℕ} (le : s ≤ t) : agrees s a b :=
  fun u hu => h u (hu.trans_le le)

theorem agrees.single (h : agrees t a b) (i : Fin n) {u : ℕ} (lt : u < t) :
    singleAt a i u ↔ singleAt b i u := by
  unfold singleAt
  apply exists_congr
  intro s
  apply exists_congr
  intro z
  by_cases e : s.val = u
  · rw [h s (by omega)]
  · simp [e]

theorem agrees.pair (h : agrees t a b) (i : Fin n) {u : ℕ} (le : u ≤ t) :
    pending a i u ↔ pending b i u := by
  unfold pending
  apply exists_congr
  intro s
  apply exists_congr
  intro p
  apply exists_congr
  intro z
  by_cases e : s.val+1 = u
  · rw [h s (by omega)]
  · simp [e]

theorem agrees.observed (h : agrees t a b) (i : Fin n) (C : ℕ → Prop) {u : ℕ} (le : u ≤ t) :
    seen C (logAt a i) u ↔ seen C (logAt b i) u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [seen,seen,logAt,logAt,ih (by omega), h.single i le,h.pair i (by omega : u ≤ t)]

theorem agrees.next (s : Fin j) (choice : Option (Action n)) :
    agrees (s.val+1) (Function.update a s choice) b ↔ agrees s.val a b ∧ choice = b s := by
  constructor
  · intro h
    refine ⟨?_, by simpa using h s (by omega)⟩
    intro u lt
    have ne : u ≠ s := fun e => by subst u; omega
    simpa [Function.update_of_ne ne] using h u (by omega)
  · rintro ⟨h,rfl⟩ u lt
    by_cases e : u = s
    · simp [e]
    · have ne : u.val ≠ s.val := fun h => e (Fin.ext h)
      rw [Function.update_of_ne e, h u (by omega)]

variable {M : Type} [AddCommMonoid M]

def slice (t : ℕ) (a : Trace n j) (f : Trace n j → M) : M :=
  ∑ b, if agrees t a b then f b else 0

theorem slice_root (a : Trace n j) (f : Trace n j → M) : slice 0 a f = ∑ b, f b := by
  simp [slice,agrees]

theorem slice_done (le : j ≤ t) (a : Trace n j) (f : Trace n j → M) : slice t a f = f a := by
  unfold slice
  rw [sum_eq_single_of_mem a (mem_univ _), if_pos (show agrees t a a from fun _ _ => rfl)]
  intro b _ ne
  exact if_neg fun h => ne (funext fun u => (h u (by omega)).symm)

theorem slice_next (s : Fin j) (a : Trace n j) (f : Trace n j → M) :
    slice s.val a f = ∑ c, slice (s.val+1) (Function.update a s c) f := by
  unfold slice
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_eq_single_of_mem (b s) (mem_univ _)]
  · simp only [agrees.next,and_true]
  · intro c _ ne
    exact if_neg fun h => ne ((agrees.next _ _).mp h).2

#print axioms slice_next
#print axioms agrees.observed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
