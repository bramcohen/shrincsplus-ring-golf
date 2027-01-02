import Mathlib

/-! HeavyReadMask2752. The firstDiff recursion is from
Uniform2752LargeFirstBits at af03faba05. A read includes the differing
bit and stops immediately after it, even for entering lanes. -/
namespace Uniform2752.Heavy.Middle.Read
open Finset
set_option autoImplicit false
noncomputable section

def firstDiff (r : ℕ) : (n : ℕ) → ℕ → (Fin n → Bool) → ℕ
  | 0, s, _ => s
  | n+1, s, w => if r ≤ s ∧ w 0 = true then s else
    firstDiff r n (s+1) (fun i => w i.succ)

theorem diff_range (r n s : ℕ) (w : Fin n → Bool) :
    s ≤ firstDiff r n s w ∧ firstDiff r n s w ≤ s+n := by
  induction n generalizing s with
  | zero => simp [firstDiff]
  | succ n ih =>
    have h := ih (s+1) (fun i => w i.succ)
    rw [firstDiff]
    split <;> omega

theorem diff_agree (r n s : ℕ) (w v : Fin n → Bool)
    (eq : ∀ i : Fin n, r ≤ s+i.val → s+i.val ≤ firstDiff r n s w → w i = v i) :
    firstDiff r n s w = firstDiff r n s v := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have bit : (r ≤ s ∧ w 0 = true) ↔ (r ≤ s ∧ v 0 = true) := by
      by_cases he : r ≤ s
      · rw [eq 0 (by simpa using he) (by simpa using (diff_range r _ s w).1)]
      · simp [he]
    rw [firstDiff,firstDiff,← bit]
    split
    · rfl
    · next miss =>
      apply ih
      intro i a b
      rw [firstDiff,if_neg miss] at eq
      exact eq i.succ (by rw [Fin.val_succ]; omega) (by rw [Fin.val_succ]; omega)

abbrev Word := Fin 4 → Bool

def stop (a : Fin 5) (b w : Word) :=
  firstDiff a.val 4 0 (fun i => xor (b i) (w i))

def reads (a : Fin 5) (b w : Word) :=
  univ.filter fun i : Fin 4 => a.val ≤ i.val ∧ i.val ≤ stop a b w

def agrees (a : Fin 5) (b w v : Word) := ∀ i ∈ reads a b w, w i = v i

theorem stop_eq {a : Fin 5} {b w v : Word} (h : agrees a b w v) :
    stop a b w = stop a b v := by
  apply diff_agree
  intro i lo hi
  have m : i ∈ reads a b w := mem_filter.mpr ⟨mem_univ _,by simpa using lo,by simpa [stop] using hi⟩
  rw [h i m]

theorem reads_eq {a : Fin 5} {b w v : Word} (h : agrees a b w v) :
    reads a b w = reads a b v := by unfold reads; rw [stop_eq h]

def pad (a : Fin 5) (b u w : Word) : Word :=
  fun i => if i ∈ reads a b w then w i else xor (u i) (w i)

theorem pad_agrees (a : Fin 5) (b u w : Word) : agrees a b w (pad a b u w) :=
  fun i hi => (if_pos hi).symm

theorem pad_involutive (a : Fin 5) (b u : Word) : Function.Involutive (pad a b u) := by
  intro w
  funext i
  have eq := reads_eq (pad_agrees a b u w)
  change (if i ∈ reads a b (pad a b u w) then pad a b u w i else xor (u i) (pad a b u w i)) = w i
  rw [← eq,pad]
  split <;> cases u i <;> cases w i <;> rfl

#print axioms diff_range
#print axioms diff_agree
#print axioms stop_eq
#print axioms reads_eq
#print axioms pad_agrees
#print axioms pad_involutive
end
end Uniform2752.Heavy.Middle.Read
