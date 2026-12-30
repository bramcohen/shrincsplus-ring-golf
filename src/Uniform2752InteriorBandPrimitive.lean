import Uniform2752InteriorBandLaneRuntime

/-! Primitive table reduction. See InteriorTransportPrimitive2752.md. -/
namespace Uniform2752InteriorBandLane
open Uniform2752InteriorBandTransport
set_option autoImplicit false
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

def dotN : List Nat → List Nat → Nat
  | x :: xs, y :: ys => Nat.add (Nat.mul x y) (dotN xs ys)
  | _, _ => 0

theorem dotN_eq (a c : List Nat) : dotN a c = dot a c := by
  induction a generalizing c with
  | nil => cases c <;> rfl
  | cons x a ih =>
    cases c with
    | nil => rfl
    | cons y c => rw [dotN,dot,ih]; rfl

def halfN (n z : Nat) :=
  let g := Nat.mul 140737488355328 (stripe 48 n)
  let k := Nat.mul n 48
  let x := Nat.mod z (Nat.pow 2 k)
  let y := Nat.shiftRight z k
  let d := Nat.sub (Nat.add g x) y
  let t := Nat.land d g
  Nat.add y (Nat.land d (Nat.sub t (Nat.shiftRight t 47)))

theorem halfN_eq (n z : Nat) : halfN n z = half 47 n z := rfl

def reduceN (k z : Nat) :=
  if k = 6 then halfN 1 (halfN 2 (halfN 4 (halfN 8 (halfN 16 (halfN 32 z)))))
  else if k = 3 then halfN 1 (halfN 2 (halfN 4 z))
  else if k = 2 then halfN 1 (halfN 2 z)
  else if k = 1 then halfN 1 z
  else reduce 47 1 k z

theorem reduceN_eq (k z : Nat) : reduceN k z = reduce 47 1 k z := by
  unfold reduceN
  repeat' first | rfl | split | subst k

def bestN (k : Nat) (cols a : List Nat) :=
  Nat.mod (reduceN k (dotN a cols)) 281474976710656

theorem bestN_eq (k : Nat) (cols a : List Nat) : bestN k cols a = best k cols a := by
  rw [bestN,dotN_eq,reduceN_eq]
  change _ % 281474976710656 = _ / 1 % 281474976710656
  rw [Nat.div_one]

def runN (k m : Nat) (rs : List (List Nat)) (cs a : List Nat) :=
  if a.length ≤ m ∧ a.all (fun u => decide (u < 2^32)) = true then bestN k cs a
  else maxdot rs a

theorem runN_eq (k m : Nat) (rs : List (List Nat)) (cs a : List Nat) :
    runN k m rs cs a = run k m rs cs a := by
  simp only [runN,run,bestN_eq]

#print axioms runN_eq
end Uniform2752InteriorBandLane
