import RetainRadix2752
import RetainPacked2752

namespace RetainBatch2752
open RetainPacked2752 (add)
set_option autoImplicit false
variable {α β : Type}

abbrev Vec := Nat → Nat
abbrev Bundles (α : Type) := List (α × Vec)

def bump (V : Vec) (e n : Nat) : Vec := fun j => if j=e then n + V j else V j

def dot (P V : Vec) (len : Nat) := add (fun j => V j * P j) len

theorem dot_zero (P : Vec) (len : Nat) : dot P (fun _ => 0) len = 0 := by
  unfold dot
  induction len with
  | zero => rfl
  | succ n ih => rw [add, ih, Nat.zero_mul, Nat.add_zero]

theorem dot_bump (P V : Vec) (e n len : Nat) :
    dot P (bump V e n) len = n * (if e < len then P e else 0) + dot P V len := by
  unfold dot
  induction len with
  | zero => simp [add]
  | succ j ih =>
    simp only [add]
    rw [ih]
    by_cases h : j=e
    · subst e
      simp [bump, Nat.add_mul, Nat.add_assoc, Nat.add_comm]
    · have iff : e < j+1 ↔ e < j := by omega
      simp only [bump, if_neg h, iff, Nat.add_assoc]

def attach [DecidableEq α] (x : (α × Nat) × Nat) : Bundles α → Bundles α
  | [] => [(x.1.1, bump (fun _ => 0) x.1.2 x.2)]
  | y :: ys =>
    if x.1.1 = y.1 then (x.1.1, bump y.2 x.1.2 x.2) :: ys
    else (x.1.1, bump (fun _ => 0) x.1.2 x.2) :: y :: ys

def render (f : α → Vec → Batch β) (xs : Bundles α) :=
  xs.flatMap fun x => f x.1 x.2

def bundle [DecidableEq α] (index : α → Nat) (bits : Nat) (f : α → Vec → Batch β)
    (xs : Batch (α × Nat)) :=
  render f ((radix (fun x => index x.1) bits xs).foldr attach [])

def cell (P : α → Vec) (len : α → Nat) (x : α × Nat) :=
  if x.2 < len x.1 then P x.1 x.2 else 0

theorem bundle_eq [DecidableEq α] (index : α → Nat) (bits : Nat) (f : α → Vec → Batch β)
    (xs : Batch (α × Nat)) (F : β → Nat) (P : α → Vec) (len : α → Nat)
    (h : ∀ a V, value F (f a V) = dot (P a) V (len a)) :
    value F (bundle index bits f xs) = value (cell P len) xs := by
  have one (x : (α × Nat) × Nat) (ys : Bundles α) :
      value F (render f (attach x ys)) =
        x.2 * cell P len x.1 + value F (render f ys) := by
    rcases x with ⟨⟨a,e⟩,n⟩
    rcases ys with _ | ⟨⟨b,V⟩,ys⟩
    · simp [attach, render, value, h, dot_bump, dot_zero, cell]
    by_cases eq : a=b
    · subst b
      simp only [attach, if_true, render, List.flatMap_cons, append_eq, h, dot_bump,
        cell, Nat.add_assoc]
    · simp [attach, eq, render, append_eq, h, dot_bump, dot_zero, cell]
  have fold (ys : Batch (α × Nat)) :
      value F (render f (ys.foldr attach [])) = value (cell P len) ys := by
    induction ys with
    | nil => rfl
    | cons x ys ih => rw [List.foldr_cons, one, ih]; rfl
  rw [bundle, fold, radix_eq]

end RetainBatch2752
