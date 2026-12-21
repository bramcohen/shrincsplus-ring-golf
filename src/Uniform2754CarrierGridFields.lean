import Uniform2754CarrierGridRuns

/-! Project sample runs once per subset. This computation is independent
of both exponents and the radix used to pack the polynomial. -/
namespace Uniform2754.CarrierGrid
open Alias29.FastRows Alias29.Alphabet Alias29.FastEnd

abbrev Point := Nat × Nat × Nat × Nat

def row (b : Nat) (m : Fin 4 → Bool) (w : Nat) : Point :=
  let f := fun j : Fin 4 => if m j then digit w j.val else cap b+1
  fields b (f 0) (f 1) (f 2) (f 3)

def evaluate (k d R : Nat) (z : Point) :=
  (z.1+z.2.1*R)^k * (z.2.2.1+z.2.2.2*R)^d

def project (b : Nat) (m : Fin 4 → Bool) (xs : Runs Nat) : Runs Point :=
  xs.map fun x => (x.1, row b m x.2)

theorem weighted_project (b : Nat) (m : Fin 4 → Bool) (xs : Runs Nat) (f : Point → Nat) :
    weighted (fun w => f (row b m w)) xs = weighted f (project b m xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold project at *
    rw [List.map_cons,weighted,weighted,ih]

theorem sample_eval {b : Nat} {xs : Runs Nat} (ok : samplesAt b = spread xs)
    (m : Fin 4 → Bool) (k d R : Nat) :
    acc (fun i => evaluate k d R (row b m (word (lookup b) i))) (radix b) =
      weighted (evaluate k d R) (project b m xs) :=
  (group_samples ok (fun w => evaluate k d R (row b m w))).trans (weighted_project _ _ _ _)

#print axioms sample_eval
end Uniform2754.CarrierGrid
