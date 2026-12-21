import Alias29PinAllCore

/-! Compress a contiguous list of equal samples once for every
subsequent evaluation of the rank polynomial. -/
namespace Uniform2754.CarrierGrid
open Alias29.FastRows Alias29.Alphabet

abbrev Runs (α : Type) := List (Nat × α)

def spread {α : Type} (xs : Runs α) :=
  xs.flatMap fun x => List.replicate x.1 x.2

def weighted {α : Type} (f : α → Nat) : Runs α → Nat
  | [] => 0
  | x::xs => x.1 * f x.2 + weighted f xs

theorem spread_sum {α : Type} (f : α → Nat) (xs : Runs α) :
    ((spread xs).map f).sum = weighted f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have aux (n : Nat) : ((List.replicate n x.2).map f).sum = n * f x.2 := by
      induction n with
      | zero => simp
      | succ n hn => rw [List.replicate_succ,List.map_cons,List.sum_cons,hn,Nat.succ_mul,Nat.add_comm]
    unfold spread at *
    rw [List.flatMap_cons,List.map_append,List.sum_append,aux,ih,weighted]

theorem acc_range (f : Nat → Nat) (n : Nat) :
    acc f n = ((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih => simp [acc,List.range_succ,ih]

def samplesAt (b : Nat) :=
  (List.range (radix b)).map (word (lookup b))

theorem group_samples {b : Nat} {xs : Runs Nat}
    (ok : samplesAt b = spread xs) (f : Nat → Nat) :
    acc (fun i => f (word (lookup b) i)) (radix b) = weighted f xs := by
  rw [acc_range,← spread_sum,← ok,samplesAt,List.map_map]
  rfl

#print axioms group_samples
end Uniform2754.CarrierGrid
