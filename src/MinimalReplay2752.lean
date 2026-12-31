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

theorem prior_gate (l p : Nat) (u : Bool) (j : Nat) :
    ok l p u j = true ↔ ok l 0 u j = true ∧ p ≤ lo j := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨h, a⟩, b⟩, c⟩
    exact ⟨⟨⟨⟨h, by omega⟩, b⟩, c⟩, by omega⟩
  · rintro ⟨⟨⟨⟨h, a⟩, b⟩, c⟩, d⟩
    exact ⟨⟨⟨h, by omega⟩, b⟩, c⟩
#print axioms prior_gate

private def suffixValues (z : Nat) (later : List (List Tab))
    (l : Nat) (u : Bool) : Array Tri := Id.run do
  let mut b := Array.replicate 129 tzero
  for j in [:NA] do
    if ok l 0 u j then
      let t := lookup (childPrior l) (u || age j == 0) (later.getD (j - l) [])
      let v := push (age j) (shiftOf l j) t
      let a := lo j
      b := b.set! a (tadd b[a]! v)
  let mut acc := baseTri z l
  for i in [:129] do
    let a := 128 - i
    acc := tadd acc b[a]!
    b := b.set! a acc
  return b

private def suffixStates (z : Nat) (later : List (List Tab)) (j : Nat) : List Tab :=
  let f := suffixValues z later (j+1) false
  let t := suffixValues z later (j+1) true
  (priors j).flatMap fun p => [(p, false, f[p]!), (p, true, t[p]!)]

private def suffixTabs (z : Nat) : Nat → List (List Tab)
  | 0 => []
  | n + 1 =>
    let t := suffixTabs z n
    suffixStates z t (NA - (n + 1)) :: t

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
  let t := suffixTabs z NA
  (List.range 7).flatMap fun a =>
    let r := firstRoot z a t
    (List.range 3).map fun e => sparseRoot 100000 (pick e r)

end Uniform2752InteriorBandSieveMinimal
