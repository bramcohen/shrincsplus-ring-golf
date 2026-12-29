import Uniform2752InteriorBandTariff
import Mathlib

/-! A split count is visited if every smaller count still leaves
unpaid weight. Later iterations preserve all the emitted terms. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
open Uniform2752InteriorBandTariff
set_option autoImplicit false

abbrev Term := List ℕ × ℕ

def step (f : ℕ → Terms → Terms) (left w : ℕ) (acc : Terms × Bool) (n : ℕ) : Terms × Bool :=
  if acc.2 then acc else (f n acc.1,decide (left ≤ n*w))

variable {f : ℕ → Terms → Terms} {left w : ℕ} {p : Term}

theorem keep (grow : ∀ n T, p ∈ T → p ∈ f n T)
    (acc : Terms × Bool) (mem : p ∈ acc.1) (xs : List ℕ) :
    p ∈ (xs.foldl (step f left w) acc).1 := by
  induction xs generalizing acc with
  | nil => exact mem
  | cons n xs ih =>
    rw [List.foldl_cons]
    apply ih
    unfold step
    split
    · exact mem
    exact grow n _ mem

theorem live (f : ℕ → Terms → Terms) (T : Terms) (n : ℕ)
    (early : ∀ j < n, j*w < left) :
    ((List.range n).foldl (step f left w) (T,false)).2 = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    simp only [step,ih (fun j hj => early j (by omega)),Bool.false_eq_true,if_false,
      decide_eq_false_iff_not,not_le]
    exact early n (by omega)

theorem visit (grow : ∀ n T, p ∈ T → p ∈ f n T)
    (T : Terms) {n limit : ℕ} (le : n ≤ limit) (early : ∀ j < n, j*w < left)
    (emit : ∀ A, p ∈ f n A) :
    p ∈ ((List.range (1 + limit)).foldl (step f left w) (T,false)).1 := by
  induction limit,le using Nat.le_induction with
  | base =>
    rw [Nat.add_comm,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      step,live f T n early]
    exact emit _
  | succ m _ ih =>
    rw [← Nat.add_assoc,List.range_succ,List.foldl_append]
    exact keep grow _ ih _

#print axioms visit
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
