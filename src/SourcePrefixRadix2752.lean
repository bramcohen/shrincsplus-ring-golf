import SourcePrefixColumns2752

/-! SourceLean2752.md, Pooling before regular column expansion. -/
namespace RetainPacked2752.Pool
open RetainBatch2752
set_option autoImplicit false

def index (x : Output) : Nat :=
  let w := x.2
  ((((w.k*32+w.x)*32+w.y)*4+w.tx)*4+w.ty)*2+x.1.toNat

def scatter (u b q : Nat) : Nat → Batch Output → Batch Column
  | 0, xs => group u b q xs
  | _+1, [] => []
  | n+1, x :: xs =>
    let halves := partition index n (x::xs)
    scatter u b q n halves.1 ++ scatter u b q n halves.2

theorem scatter_value (u b q : Nat) (F : Column → Nat) (n : Nat) (xs : Batch Output) :
    value F (scatter u b q n xs) = value (fun x => value F (regularGood u b q x)) xs := by
  induction n generalizing xs with
  | zero => exact group_eq u b q F xs
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [scatter, append_eq, ih, ih]
      exact partition_eq _ _ _ _

def inputs (u b q : Nat) (xs : Batch Output) (ys : Batch Entry) :=
  scatter u b q 20 xs ++ expand (freshColumns q) ys

theorem inputs_eq (u b q : Nat) (F : Column → Nat) (xs : Batch Output) (ys : Batch Entry) :
    value F (inputs u b q xs ys) =
    value F (expand (regularGood u b q) xs ++ expand (freshColumns q) ys) := by
  rw [inputs, append_eq, append_eq, scatter_value, expand_eq F (regularGood u b q)]

#print axioms scatter_value
#print axioms inputs_eq
end RetainPacked2752.Pool
