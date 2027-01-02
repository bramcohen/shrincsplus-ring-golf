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

/-- Candidate tables only. Each client checks the weighted encoding in tab_ok. -/
def buildAgg (z e h : Nat) : List (Nat × Nat) := Id.run do
  let mut sums := Array.replicate 4386 (0 : Nat)
  for a in [:7] do
    if Uniform2752InteriorBandSieveBinsRef.eta a z == h then
      let w := Uniform2752InteriorBandSieveBinsRef.fee a z
      for (k, v) in minTab z a e do
        let x := sums[k]!
        sums := sums.set! k (x + w * v)
  let mut out : List (Nat × Nat) := []
  for k in [:4386] do
    let x := sums[k]!
    if x != 0 then
      out := (k, x) :: out
  return out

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

end Uniform2752InteriorBandSieveMinimalLookup
