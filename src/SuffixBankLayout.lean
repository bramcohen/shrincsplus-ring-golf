import Uniform2752ScreenCensus
import Uniform2752UnrankWords

/-! §3.4. Suffix counts for the two halves of every 2,752 rank.
Table 0 holds the empty suffix. Tables 1 through 11 cover constant
width 54, tables 12 through 22 cover constant width 43, and table
23 holds the clipped left half of HT3. All sums 0 through 435 have
a cell, so every table has the same address arithmetic. -/

namespace Alias29.U2752.SuffixBank
open Uniform2752
open Uniform2752.CountScreen (layer newV)
open Uniform2752.Rank.WordScan (Table build Fits)
open Uniform2753.CountScreen (Digits)
set_option autoImplicit false

def first (l : Fin 4) := ((layer l.val).plain + 9 + 1) / 2
def second (l : Fin 4) := ((layer l.val).plain + 9) / 2

/-- Express the public widths at the two lengths used by WordScan.run. -/
def widths (l : Fin 4) : Digits (first l + second l) :=
  fun i => (layer l.val).widths (Fin.cast (by unfold first second; omega) i)

def part (l : Fin 4) (right : Bool) : List Nat :=
  if right then List.ofFn (Rank.right (widths l)) else List.ofFn (Rank.left (widths l))

def profile (j : Nat) : List Nat :=
  if j ≤ 11 then List.replicate j 54
  else if j = 23 then 42 :: List.replicate 10 43
  else List.replicate (j-11) 43

/-- Depth zero is the split product. At depth d+1 the current digit
has been stripped off and only the remaining widths count. -/
def slot (l : Fin 4) (right : Bool) (depth : Nat) : Nat :=
  let n := (part l right).length - depth
  if n = 0 ∨ l.val % 2 = 0 then n
  else if l.val = 3 ∧ right = false ∧ depth = 0 then 23
  else 11 + n

theorem shape : ∀ l : Fin 4, newV l.val < 436 ∧ first l = 11 ∧ second l = 10 + l.val % 2 ∧
    ∀ i, widths l i ≤ 54 := by decide +kernel

theorem layout : ∀ (l : Fin 4) (right : Bool) (d : Nat), d ≤ (part l right).length →
    slot l right d < 24 ∧ profile (slot l right d) = (part l right).drop d := by
  decide +kernel

/-- The same split table supplies both inputs of the HT1 product. -/
theorem heads :
    [0,1,2,3].map (fun l => (slot l false 0, slot l true 0)) =
      [(11,10),(22,22),(11,10),(23,22)] := by decide +kernel

/-- Each half needs its initial table and one tail per digit.
All 24 slots occur among these 94 possible references. -/
theorem uses :
    ([0,1,2,3].map (fun l => first l + second l + 2)).sum = 94 ∧
    ∀ j : Fin 24, ∃ l : Fin 4, ∃ r : Bool, ∃ d : Fin 12,
      d.val ≤ (part l r).length ∧ slot l r d.val = j.val := by decide +kernel

def tables : Vector Table 24 := Vector.ofFn fun j => (build (profile j.val).get).table

/-- The suffix at one recursive call to WordScan.build. -/
structure Ref (l : Fin 4) (right : Bool) (d : Nat) {n : Nat} (w : Digits n) : Prop where
  fits : Fits w
  depth : d ≤ (part l right).length
  suffix : List.ofFn w = (part l right).drop d

theorem left (l : Fin 4) : Ref l false 0 (Rank.left (widths l)) :=
  ⟨⟨(shape l).2.1.le, fun _ => (shape l).2.2.2 _⟩, Nat.zero_le _, rfl⟩

theorem right (l : Fin 4) : Ref l true 0 (Rank.right (widths l)) :=
  ⟨⟨by rw [(shape l).2.2.1]; omega, fun _ => (shape l).2.2.2 _⟩, Nat.zero_le _, rfl⟩

variable {l : Fin 4} {r : Bool} {d n : Nat}

theorem Ref.tail {w : Digits (n+1)} (h : Ref l r d w) : Ref l r (d+1) (Fin.tail w) := by
  have len := congrArg List.length h.suffix
  rw [List.length_ofFn, List.length_drop] at len
  refine ⟨h.fits.tail, by omega, ?_⟩
  rw [← List.drop_drop, ← h.suffix, List.ofFn_succ]
  rfl

private theorem table_eq {xs : List Nat} {w : Digits n} (eq : xs = List.ofFn w) :
    (build xs.get).table = (build w).table := by
  have len : n = xs.length := by rw [eq, List.length_ofFn]
  subst n
  rw [List.ofFn_injective ((List.ofFn_get xs).trans eq)]

theorem Ref.index {w : Digits n} (h : Ref l r d w) :
    tables[slot l r d]'(layout l r d h.depth).1 = (build w).table := by
  rw [tables, Vector.getElem_ofFn]
  exact table_eq ((layout l r d h.depth).2.trans h.suffix.symm)

#print axioms shape
#print axioms layout
#print axioms heads
#print axioms uses
#print axioms left
#print axioms right
#print axioms Ref.tail
#print axioms Ref.index
end Alias29.U2752.SuffixBank
