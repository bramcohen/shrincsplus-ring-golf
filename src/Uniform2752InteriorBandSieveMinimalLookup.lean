import Mathlib.Tactic.Eval
import Uniform2752InteriorBandSieveBinsRef
import Uniform2752InteriorBandSieveMinimalTable0
import Uniform2752InteriorBandSieveMinimalTable1
import Uniform2752InteriorBandSieveMinimalTable2
import Uniform2752InteriorBandSieveMinimalTable3
import Uniform2752InteriorBandSieveMinimalTable4
import Uniform2752InteriorBandSieveMinimalTable5
import Uniform2752InteriorBandSieveMinimalTable6

/-!
`minimal()` by table lookup: `minFast` reads the sparse table of `(z1, a1, e)`
at `m·129 + g`, and `minimal_fast` proves it equal to the reference
`Uniform2752InteriorBandSieveRef.minimal` at every key.
-/

namespace Uniform2752InteriorBandSieveMinimalLookup
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveMinimal Uniform2752InteriorBandSieveMinimalSparse

def minTab (z1 a1 e : Nat) : List (Nat × Nat) :=
  match z1 with
  | 0 => Uniform2752InteriorBandSieveMinimalTable0.tab a1 e
  | 1 => Uniform2752InteriorBandSieveMinimalTable1.tab a1 e
  | 2 => Uniform2752InteriorBandSieveMinimalTable2.tab a1 e
  | 3 => Uniform2752InteriorBandSieveMinimalTable3.tab a1 e
  | 4 => Uniform2752InteriorBandSieveMinimalTable4.tab a1 e
  | 5 => Uniform2752InteriorBandSieveMinimalTable5.tab a1 e
  | 6 => Uniform2752InteriorBandSieveMinimalTable6.tab a1 e
  | _ => []

def minFast (m g a1 z1 e : Nat) : Nat :=
  if g ≤ 128 ∧ e ≤ 2 ∧ a1 ≤ 6 ∧ z1 ≤ 6 then lookT (m * 129 + g) (minTab z1 a1 e) else 0

theorem minimal_fast (m g a1 z1 e : Nat) : minimal m g a1 z1 e = minFast m g a1 z1 e := by
  unfold minFast
  by_cases h : g ≤ 128 ∧ e ≤ 2 ∧ a1 ≤ 6 ∧ z1 ≤ 6
  · rw [if_pos h]
    rcases (by omega : z1 = 0 ∨ z1 = 1 ∨ z1 = 2 ∨ z1 = 3 ∨ z1 = 4 ∨ z1 = 5 ∨ z1 = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact minimal_of_table (by simp only [GS]; omega) h.2.1 ((Uniform2752InteriorBandSieveMinimalTable0.tab_ok a1 (by omega) e (by omega)).1)
        (Uniform2752InteriorBandSieveMinimalTable0.tab_ok a1 (by omega) e (by omega)).2
    · exact minimal_of_table (by simp only [GS]; omega) h.2.1 ((Uniform2752InteriorBandSieveMinimalTable1.tab_ok a1 (by omega) e (by omega)).1)
        (Uniform2752InteriorBandSieveMinimalTable1.tab_ok a1 (by omega) e (by omega)).2
    · exact minimal_of_table (by simp only [GS]; omega) h.2.1 ((Uniform2752InteriorBandSieveMinimalTable2.tab_ok a1 (by omega) e (by omega)).1)
        (Uniform2752InteriorBandSieveMinimalTable2.tab_ok a1 (by omega) e (by omega)).2
    · exact minimal_of_table (by simp only [GS]; omega) h.2.1 ((Uniform2752InteriorBandSieveMinimalTable3.tab_ok a1 (by omega) e (by omega)).1)
        (Uniform2752InteriorBandSieveMinimalTable3.tab_ok a1 (by omega) e (by omega)).2
    · exact minimal_of_table (by simp only [GS]; omega) h.2.1 ((Uniform2752InteriorBandSieveMinimalTable4.tab_ok a1 (by omega) e (by omega)).1)
        (Uniform2752InteriorBandSieveMinimalTable4.tab_ok a1 (by omega) e (by omega)).2
    · exact minimal_of_table (by simp only [GS]; omega) h.2.1 ((Uniform2752InteriorBandSieveMinimalTable5.tab_ok a1 (by omega) e (by omega)).1)
        (Uniform2752InteriorBandSieveMinimalTable5.tab_ok a1 (by omega) e (by omega)).2
    · exact minimal_of_table (by simp only [GS]; omega) h.2.1 ((Uniform2752InteriorBandSieveMinimalTable6.tab_ok a1 (by omega) e (by omega)).1)
        (Uniform2752InteriorBandSieveMinimalTable6.tab_ok a1 (by omega) e (by omega)).2
  · rw [if_neg h]
    apply Classical.byContradiction
    intro h0
    exact h (minimal_box h0)


def buildAggTab (z1 e eta' : Nat) : List (Nat × Nat) :=
  let arr := (List.range 7).foldl (fun (a : Array Nat) a1 =>
    if Uniform2752InteriorBandSieveBinsRef.eta a1 z1 == eta' then
      let f := Uniform2752InteriorBandSieveBinsRef.fee a1 z1
      (minTab z1 a1 e).foldl (fun acc p =>
        acc.set! p.1 (acc.getD p.1 0 + f * p.2)) a
    else a) (Array.replicate 4387 0)
  (List.range 4387).foldl (fun acc k =>
    let v := arr.getD k 0
    if v == 0 then acc else (k, v) :: acc) []

end Uniform2752InteriorBandSieveMinimalLookup
