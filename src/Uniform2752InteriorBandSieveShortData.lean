import Mathlib.Tactic.Eval
import Uniform2752InteriorBandSieveChains

/-!
The 42,806 short sets as literals, by first arc, each chunk checked against
`chunkA arcsL` by the kernel. `shortSets_lit` gives `shortSets` as their
concatenation, in the order of `shortSets`.
-/

namespace Uniform2752InteriorBandSieveShortData
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveChains

set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 0

noncomputable def sl0 : List (List Nat) := eval% (chunkA arcsL 0)

theorem c0 : chunkA arcsL 0 = sl0 := by decide +kernel

noncomputable def sl1 : List (List Nat) := eval% (chunkA arcsL 1)

theorem c1 : chunkA arcsL 1 = sl1 := by decide +kernel

noncomputable def sl2 : List (List Nat) := eval% (chunkA arcsL 2)

theorem c2 : chunkA arcsL 2 = sl2 := by decide +kernel

noncomputable def sl3 : List (List Nat) := eval% (chunkA arcsL 3)

theorem c3 : chunkA arcsL 3 = sl3 := by decide +kernel

noncomputable def sl4 : List (List Nat) := eval% (chunkA arcsL 4)

theorem c4 : chunkA arcsL 4 = sl4 := by decide +kernel

noncomputable def sl5 : List (List Nat) := eval% (chunkA arcsL 5)

theorem c5 : chunkA arcsL 5 = sl5 := by decide +kernel

noncomputable def sl6 : List (List Nat) := eval% (chunkA arcsL 6)

theorem c6 : chunkA arcsL 6 = sl6 := by decide +kernel

noncomputable def sl7 : List (List Nat) := eval% (chunkA arcsL 7)

theorem c7 : chunkA arcsL 7 = sl7 := by decide +kernel

noncomputable def sl8 : List (List Nat) := eval% (chunkA arcsL 8)

theorem c8 : chunkA arcsL 8 = sl8 := by decide +kernel

noncomputable def sl9 : List (List Nat) := eval% (chunkA arcsL 9)

theorem c9 : chunkA arcsL 9 = sl9 := by decide +kernel

noncomputable def sl10 : List (List Nat) := eval% (chunkA arcsL 10)

theorem c10 : chunkA arcsL 10 = sl10 := by decide +kernel

noncomputable def sl11 : List (List Nat) := eval% (chunkA arcsL 11)

theorem c11 : chunkA arcsL 11 = sl11 := by decide +kernel

noncomputable def sl12 : List (List Nat) := eval% (chunkA arcsL 12)

theorem c12 : chunkA arcsL 12 = sl12 := by decide +kernel

noncomputable def sl13 : List (List Nat) := eval% (chunkA arcsL 13)

theorem c13 : chunkA arcsL 13 = sl13 := by decide +kernel

noncomputable def sl14 : List (List Nat) := eval% (chunkA arcsL 14)

theorem c14 : chunkA arcsL 14 = sl14 := by decide +kernel

noncomputable def sl15 : List (List Nat) := eval% (chunkA arcsL 15)

theorem c15 : chunkA arcsL 15 = sl15 := by decide +kernel

noncomputable def sl16 : List (List Nat) := eval% (chunkA arcsL 16)

theorem c16 : chunkA arcsL 16 = sl16 := by decide +kernel

noncomputable def sl17 : List (List Nat) := eval% (chunkA arcsL 17)

theorem c17 : chunkA arcsL 17 = sl17 := by decide +kernel

noncomputable def sl18 : List (List Nat) := eval% (chunkA arcsL 18)

theorem c18 : chunkA arcsL 18 = sl18 := by decide +kernel

noncomputable def sl19 : List (List Nat) := eval% (chunkA arcsL 19)

theorem c19 : chunkA arcsL 19 = sl19 := by decide +kernel

noncomputable def sl20 : List (List Nat) := eval% (chunkA arcsL 20)

theorem c20 : chunkA arcsL 20 = sl20 := by decide +kernel

noncomputable def sl21 : List (List Nat) := eval% (chunkA arcsL 21)

theorem c21 : chunkA arcsL 21 = sl21 := by decide +kernel

noncomputable def sl22 : List (List Nat) := eval% (chunkA arcsL 22)

theorem c22 : chunkA arcsL 22 = sl22 := by decide +kernel

noncomputable def sl23 : List (List Nat) := eval% (chunkA arcsL 23)

theorem c23 : chunkA arcsL 23 = sl23 := by decide +kernel

noncomputable def slOf : Nat → List (List Nat)
  | 0 => sl0
  | 1 => sl1
  | 2 => sl2
  | 3 => sl3
  | 4 => sl4
  | 5 => sl5
  | 6 => sl6
  | 7 => sl7
  | 8 => sl8
  | 9 => sl9
  | 10 => sl10
  | 11 => sl11
  | 12 => sl12
  | 13 => sl13
  | 14 => sl14
  | 15 => sl15
  | 16 => sl16
  | 17 => sl17
  | 18 => sl18
  | 19 => sl19
  | 20 => sl20
  | 21 => sl21
  | 22 => sl22
  | 23 => sl23
  | _ => []

theorem chunk_eq : ∀ j, chunkA arcsL j = slOf j
  | 0 => c0
  | 1 => c1
  | 2 => c2
  | 3 => c3
  | 4 => c4
  | 5 => c5
  | 6 => c6
  | 7 => c7
  | 8 => c8
  | 9 => c9
  | 10 => c10
  | 11 => c11
  | 12 => c12
  | 13 => c13
  | 14 => c14
  | 15 => c15
  | 16 => c16
  | 17 => c17
  | 18 => c18
  | 19 => c19
  | 20 => c20
  | 21 => c21
  | 22 => c22
  | 23 => c23
  | j + 24 => by rw [chunk_big (j + 24) (by omega)]; rfl

theorem shortSets_lit : shortSets = (List.range' 0 NA).flatMap slOf := by
  rw [shortSets_split, arcs_eq]
  exact congrArg (fun f => (List.range' 0 NA).flatMap f) (funext chunk_eq)

#print axioms c0
#print axioms c1
#print axioms c2
#print axioms c3
#print axioms c4
#print axioms c5
#print axioms c6
#print axioms c7
#print axioms c8
#print axioms c9
#print axioms c10
#print axioms c11
#print axioms c12
#print axioms c13
#print axioms c14
#print axioms c15
#print axioms c16
#print axioms c17
#print axioms c18
#print axioms c19
#print axioms c20
#print axioms c21
#print axioms c22
#print axioms c23
#print axioms chunk_eq
#print axioms shortSets_lit

end Uniform2752InteriorBandSieveShortData
