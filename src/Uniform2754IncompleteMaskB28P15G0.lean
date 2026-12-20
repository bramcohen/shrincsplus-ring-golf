import Uniform2754IncompleteMaskData
import Mathlib.Tactic.Eval
/-!
The slot and mask tables of cut 28, penalty 15, good flag `false` at load 28, kernel-checked
(judeallred-f1, CH40b).

`SM` is computed by `eval%` (`IncompleteMaskData.genAll`).  It is used only through the
kernel-checked declarations `st_i` (each `decide +kernel` on `stChk`) and `mt_a` (on `mtChk`), and
`bnd` is what they give: every mask table bounds the mask product of the slot polynomials.
-/
namespace Uniform2754.IncompleteMaskB28P15G0

open IncompleteSlots IncompletePoly2 IncompleteSlotRoots IncompleteMaskEval IncompleteMaskData

-- Synchronous elaboration: the memory of each kernel check is released before the next one starts.
set_option Elab.async false

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def SM : List (List P2) × List (List P2) := eval% genAll 28 15 false

noncomputable def ST : List (List P2) := SM.1
noncomputable def MT : List (List P2) := SM.2
set_option maxRecDepth 100000 in
theorem st_0 : stChk 28 15 false ST 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem st_1 : stChk 28 15 false ST 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem st_2 : stChk 28 15 false ST 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem st_3 : stChk 28 15 false ST 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_0 : mtChk ST MT 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_1 : mtChk ST MT 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_2 : mtChk ST MT 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_3 : mtChk ST MT 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_4 : mtChk ST MT 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_5 : mtChk ST MT 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_6 : mtChk ST MT 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_7 : mtChk ST MT 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_8 : mtChk ST MT 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_9 : mtChk ST MT 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_10 : mtChk ST MT 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_11 : mtChk ST MT 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_12 : mtChk ST MT 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_13 : mtChk ST MT 13 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_14 : mtChk ST MT 14 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_15 : mtChk ST MT 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_16 : mtChk ST MT 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_17 : mtChk ST MT 17 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_18 : mtChk ST MT 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_19 : mtChk ST MT 19 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_20 : mtChk ST MT 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_21 : mtChk ST MT 21 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_22 : mtChk ST MT 22 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_23 : mtChk ST MT 23 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_24 : mtChk ST MT 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_25 : mtChk ST MT 25 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_26 : mtChk ST MT 26 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_27 : mtChk ST MT 27 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_28 : mtChk ST MT 28 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem mt_29 : mtChk ST MT 29 = true := by decide +kernel
theorem st_ok : ∀ i < 4, stChk 28 15 false ST i = true
  | 0, _ => st_0 | 1, _ => st_1 | 2, _ => st_2 | 3, _ => st_3
  | _ + 4, h => absurd h (by omega)

theorem mt_ok : ∀ a ≤ 29, mtChk ST MT a = true
  | 0, _ => mt_0
  | 1, _ => mt_1
  | 2, _ => mt_2
  | 3, _ => mt_3
  | 4, _ => mt_4
  | 5, _ => mt_5
  | 6, _ => mt_6
  | 7, _ => mt_7
  | 8, _ => mt_8
  | 9, _ => mt_9
  | 10, _ => mt_10
  | 11, _ => mt_11
  | 12, _ => mt_12
  | 13, _ => mt_13
  | 14, _ => mt_14
  | 15, _ => mt_15
  | 16, _ => mt_16
  | 17, _ => mt_17
  | 18, _ => mt_18
  | 19, _ => mt_19
  | 20, _ => mt_20
  | 21, _ => mt_21
  | 22, _ => mt_22
  | 23, _ => mt_23
  | 24, _ => mt_24
  | 25, _ => mt_25
  | 26, _ => mt_26
  | 27, _ => mt_27
  | 28, _ => mt_28
  | 29, _ => mt_29
  | _ + 30, h => absurd h (by omega)

/-- **The mask tables of cut 28, penalty 15, good `false`.** -/
theorem bnd (capf : ℕ → ℕ → ℕ → ℕ) (hc : CapOk capf) (a : ℕ) (ha : a ≤ 29) :
    ∀ m < 16, Bnd (tabAt MT a m)
      (maskPoly (fun i p => slot capf (15 : ℕ) false (i + 1) (28 + i + 1) 28 p) (slotsOf m) a) (29 - a)
      ∧ cellsOk (IncompleteCells.hm W Bb 30) (tabAt MT a m) = true :=
  mask_bnd capf hc 15 (by decide) 28 (by decide) false ST MT st_ok mt_ok a ha

#print axioms bnd

end Uniform2754.IncompleteMaskB28P15G0
