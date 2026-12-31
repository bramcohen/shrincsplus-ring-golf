import Uniform2752CarryPath
import Alias29Refusal

namespace Alias29.Shortage.Keys.Family
open Alias29.SearchCost
open scoped Classical
set_option autoImplicit false

/-- The list induction over an abstract tape. -/
theorem exhausted_eq_lost {S ι : Type} [Fintype ι] [DecidableEq ι]
    (v : Alias29.SignRetry.Visit S (BitVec 256)) (G A : BitVec 256 → Bool) (f : ι → BitVec 256)
    (hdec : ∀ n k s x, match v n k s x with
      | Alias29.SignRetry.Decision.issue => G x = true
      | Alias29.SignRetry.Decision.retry _ => G x = false ∧ A x = true
      | Alias29.SignRetry.Decision.skip _ => G x = false ∧ A x = false) :
    ∀ (n : ℕ) (L : List ι) (hL : L.length = n) (tape : Fin n → BitVec 256)
      (htape : ∀ i : Fin n, tape i = f (L.get (i.cast hL.symm))) (k : ℕ) (s : S),
      Alias29.SignRetry.exhausted v n k s tape = lost G A f L k := by
  intro n
  induction n with
  | zero =>
    intro L hL tape htape k s
    cases L with
    | nil => rfl
    | cons a as => simp at hL
  | succ n ih =>
    intro L hL tape htape k s
    cases L with
    | nil => simp at hL
    | cons a as =>
      have hL' : as.length = n := by simpa using hL
      cases k with
      | zero => rfl
      | succ k =>
        have h0 : tape 0 = f a := htape 0
        have h := hdec n k s (tape 0)
        have ih' := fun k' s' => ih as hL' (fun i => tape i.succ) (fun i => htape i.succ) k' s'
        rw [h0] at h
        simp only [Alias29.SignRetry.exhausted, lost, h0]
        cases hv : v n k s (f a) with
        | issue =>
          rw [hv] at h
          simp [h]
        | skip u =>
          rw [hv] at h
          rw [if_neg (by simp [h.1]), if_neg (by simp [h.2])]
          exact ih' (k+1) u
        | retry u =>
          rw [hv] at h
          rw [if_neg (by simp [h.1]), if_pos h.2]
          exact ih' k u

#print axioms exhausted_eq_lost
end Alias29.Shortage.Keys.Family
