import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

namespace Uniform2752.Retain
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Weight selected entries by their rates. Keep unselected entries in order. -/
def pick : List ℕ → (List ℕ → ℕ → ℚ) → ℚ
  | [], f => f [] 0
  | u :: xs, f =>
    pick xs (fun ys i => f (u :: ys) i) + (u : ℚ) * pick xs (fun ys i => f ys (i+1))

/-- Distribute r chosen entries between two destinations. -/
def distribute : ℕ → (ℕ → ℕ → ℚ) → ℚ
  | 0, f => f 0 0
  | r+1, f => distribute r (fun i j => f (i+1) j) + distribute r (fun i j => f i (j+1))

theorem pick_add (xs : List ℕ) (f g : List ℕ → ℕ → ℚ) :
    pick xs (fun ys i => f ys i + g ys i) = pick xs f + pick xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons u xs ih =>
    simp only [pick]
    rw [ih (fun ys i => f (u :: ys) i) (fun ys i => g (u :: ys) i),
        ih (fun ys i => f ys (i+1)) (fun ys i => g ys (i+1))]
    ring

theorem pick_mul (xs : List ℕ) (a : ℚ) (f : List ℕ → ℕ → ℚ) :
    pick xs (fun ys i => a * f ys i) = a * pick xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons u xs ih =>
    simp only [pick]
    rw [ih (fun ys i => f (u :: ys) i), ih (fun ys i => f ys (i+1))]
    ring

theorem pick_swap (xs ys : List ℕ) (f : List ℕ → ℕ → List ℕ → ℕ → ℚ) :
    pick xs (fun x i => pick ys (f x i)) =
    pick ys (fun y j => pick xs (fun x i => f x i y j)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons u xs ih =>
    simp only [pick]
    rw [ih (fun x i => f (u :: x) i), ih (fun x i => f x (i+1))]
    rw [pick_add, pick_mul]

theorem distribute_pick (r : ℕ) (xs : List ℕ) (f : ℕ → ℕ → List ℕ → ℕ → ℚ) :
    distribute r (fun i j => pick xs (f i j)) =
    pick xs (fun x n => distribute r (fun i j => f i j x n)) := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    simp only [distribute]
    rw [ih (fun i j => f (i+1) j), ih (fun i j => f i (j+1)), pick_add]

theorem distribute_add (r s : ℕ) (f : ℕ → ℕ → ℚ) :
    distribute (r+s) f =
    distribute r (fun i j => distribute s (fun u v => f (i+u) (j+v))) := by
  induction r generalizing f with
  | zero => simp [distribute]
  | succ r ih =>
    rw [Nat.succ_add, distribute, distribute, ih, ih]
    simp only [Nat.succ_add, Nat.add_succ]

theorem two (xs : List ℕ) (f : List ℕ → ℕ → ℕ → ℚ) :
    pick xs (fun ys i => pick ys (fun zs j => f zs i j)) =
    pick xs (fun zs r => distribute r (f zs)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons u xs ih =>
    simp only [pick, distribute]
    rw [pick_add, pick_mul, pick_add]
    rw [ih (fun zs => f (u :: zs)), ih (fun zs i j => f zs i (j+1)),
        ih (fun zs i j => f zs (i+1) j)]
    ring

theorem distribute_congr (r : ℕ) {f g : ℕ → ℕ → ℚ}
    (h : ∀ i j, i+j = r → f i j = g i j) : distribute r f = distribute r g := by
  induction r generalizing f g with
  | zero => exact h 0 0 rfl
  | succ r ih =>
    rw [distribute, distribute]
    exact congrArg₂ (· + ·) (ih (fun i j e => h (i+1) j (by omega)))
      (ih (fun i j e => h i (j+1) (by omega)))

theorem two_groups (xs ys : List ℕ) (f : ℕ → ℕ → ℕ → ℚ) :
    pick ys (fun y u => pick xs (fun x i =>
      pick y (fun _ v => pick x (fun _ j => f (i+u) (j+v) (u+v))))) =
    pick xs (fun _ r => pick ys (fun _ a =>
      distribute (r+a) (fun b p => f b p a))) := by
  rw [pick_swap ys xs (fun y u x i =>
    pick y (fun _ v => pick x (fun _ j => f (i+u) (j+v) (u+v))))]
  have eq (x : List ℕ) (i : ℕ) :
      pick ys (fun y u => pick y (fun _ v => pick x (fun _ j => f (i+u) (j+v) (u+v)))) =
      pick x (fun _ j => pick ys (fun _ a =>
        distribute a (fun u v => f (i+u) (j+v) a))) := by
    rw [two ys (fun _ u v => pick x (fun _ j => f (i+u) (j+v) (u+v)))]
    simp_rw [distribute_pick]
    rw [pick_swap]
    apply congrArg (pick x)
    funext z j
    apply congrArg (pick ys)
    funext y a
    exact distribute_congr a (fun u v h => by rw [h])
  simp_rw [eq]
  rw [two xs (fun _ i j => pick ys (fun _ a => distribute a (fun u v => f (i+u) (j+v) a)))]
  simp_rw [distribute_pick, distribute_add]

/-- The older group xs can be selected at seven. Both groups may be
    selected at eight or at assignment. The last argument tracks the
    number selected from ys, which is excluded at seven. -/
theorem three (xs ys : List ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℚ) :
    pick xs (fun x n => pick ys (fun y u => pick x (fun z i =>
      pick y (fun _ v => pick z (fun _ j => f n (i+u) (j+v) (u+v)))))) =
    pick xs (fun _ r => distribute r (fun n t =>
      pick ys (fun _ a => distribute (t+a) (fun b p => f n b p a)))) := by
  simp_rw [two_groups]
  exact two xs (fun _ n t => pick ys (fun _ a => distribute (t+a) (fun b p => f n b p a)))

end Uniform2752.Retain
