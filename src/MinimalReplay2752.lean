import Uniform2752InteriorBandSieveMinimalSparse
import Mathlib.Tactic.Eval

namespace Uniform2752InteriorBandSieveMinimal
open Uniform2752InteriorBandSieveRef

def sharedTabs (z : Nat) : Nat → List (List Tab)
  | 0 => []
  | n + 1 =>
    let t := sharedTabs z n
    states z t (NA - (n + 1)) :: t

theorem sharedTabs_eq (z n : Nat) : sharedTabs z n = tabsFrom z n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sharedTabs, tabsFrom, ih]
#print axioms sharedTabs_eq

def sparseRoot : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n + 1, x =>
    if x = 0 then [] else
    let j := x.log2 / FW
    let c := x >>> (FW * j)
    (j, c) :: sparseRoot n (x - (c <<< (FW * j)))

private def firstRoot (zf a1 : Nat) (T : List (List Tab)) : Tri :=
  (List.range NA).foldl
    (fun acc j =>
      if ok 0 0 false j = true ∧ (if lo j = 0 then age j + 1 else 0) = a1 then
        tadd acc (push (age j) (shiftOf 0 j) (lookup 0 (age j == 0) (T.getD j [])))
      else acc)
    (if a1 = 0 then baseTri zf 0 else tzero)

def replayMinimal (z : Nat) : List (List (Nat × Nat)) :=
  let t := sharedTabs z NA
  (List.range 7).flatMap fun a =>
    let r := firstRoot z a t
    (List.range 3).map fun e => sparseRoot 100000 (pick e r)

def select3 (height : Nat) (rows : List (List (Nat × Nat)))
    (r c : Nat) : List (Nat × Nat) :=
  if r < height ∧ c < 3 then rows.getD (3*r+c) [] else []

end Uniform2752InteriorBandSieveMinimal
