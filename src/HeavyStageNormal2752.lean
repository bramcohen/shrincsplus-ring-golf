import HeavyMiddlePaths2752

namespace Uniform2752.Heavy.Middle
open Finset
set_option autoImplicit false
noncomputable section
variable {I : Type} [Fintype I]

def shift (u : ℚ) (s : Vec I × Vec I) : Vec I × Vec I :=
  (s.1, fun i => s.2 i + u * s.1 i)

def withNormal (u : ℚ) (b : Block I) : Block I :=
  ⟨b.plain, fun i j => b.change i j + u * b.plain i j⟩

theorem shift_push (u : ℚ) (s : Vec I × Vec I) (b : Block I) :
    push (shift u s) b = shift u (push s b) := by
  refine Prod.ext rfl ?_
  funext j
  simp only [shift,push,Pi.add_apply,left,add_mul,sum_add_distrib,mul_sum,mul_assoc]
  ring

theorem shift_fold (u : ℚ) (s : Vec I × Vec I) (ls : List (Block I)) :
    ls.foldl push (shift u s) = shift u (ls.foldl push s) := by
  induction ls generalizing s with
  | nil => rfl
  | cons b ls ih => rw [List.foldl_cons,List.foldl_cons,shift_push,ih]

theorem head_push (u : ℚ) (s : Vec I × Vec I) (b : Block I) :
    push (shift u s) b = push s (withNormal u b) := by
  rw [shift_push]
  refine Prod.ext rfl ?_
  funext j
  have comm (i : I) : s.1 i * (u * b.plain i j) = u * (s.1 i * b.plain i j) := by ring
  simp only [shift,push,withNormal,Pi.add_apply,left,mul_add,sum_add_distrib,mul_sum,
    comm,mul_assoc]
  ring

theorem insert_normal (u : ℚ) (s : Vec I × Vec I) (pre post : List (Block I)) (b : Block I) :
    (pre ++ b :: post).foldl push (shift u s) =
      (pre ++ withNormal u b :: post).foldl push s := by
  rw [List.foldl_append,List.foldl_append,shift_fold,List.foldl_cons,List.foldl_cons,head_push]

theorem maximum_le {L : Type} {n : ℕ} (B : Fin n → Stage I L) (f : Fin n → L) (e : ℕ) :
    maximum B f ≤ e ↔ ∀ i, (B i (f i)).test ≤ e := by
  induction n with
  | zero => simp [maximum]
  | succ n ih =>
    rw [maximum,max_le_iff,ih]
    exact ⟨fun h i => Fin.cases h.1 h.2 i,fun h => ⟨h 0,fun i => h i.succ⟩⟩

#print axioms shift_push
#print axioms shift_fold
#print axioms head_push
#print axioms insert_normal
#print axioms maximum_le
end
end Uniform2752.Heavy.Middle
