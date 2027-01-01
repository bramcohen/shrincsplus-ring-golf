import Uniform2752RetainedFrontWalk

/-!
The checks that turn evaluations of the walk into values of the sieve's main
part `mainH`. For one rate `r` and one `i`, `mainChk` asks that the width-`0`
walk (the sum of all fields) fits in 320 bits, and that the `i`-th term of
`mainH` at every `(h, col)`, read from the width-`320` walk, is entry
`21 h + col` of a sparse literal `L` (`look`, zero where absent). `term_eq` gives the term of
the reference `partialRef` from that check, and `mainH_eq` sums the terms over
`i < 30` for `q = 29`.
-/

namespace Uniform2752RetainedFrontMain
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveUpperRef
open Uniform2752InteriorBandSievePacked Uniform2752RetainedFrontWalk

/-- `caps(29)`, as a literal. -/
def caps29 : List Nat := [289, 405, 637, 1101, 2029]

/-- The `i`-th term of `mainH` at `(h, col)`, from the packed partials `P`. -/
def termP (i P h col : Nat) : Nat :=
  if min i CUT ≤ h then ceildiv (fieldAt 320 P (21 * (h - min i CUT) + col)) (FAR * NEAR * T ^ i) else 0

/-- One `(r, i)`: the width-`0` sum fits, and every term is entry `21 h + col` of `L`. -/
def mainChk (i S P : Nat) (L : List (Nat × Nat)) : Bool :=
  decide (S < 2 ^ 320) && (List.range 8).all fun h => (List.range 21).all fun col =>
    termP i P h col == look (21 * h + col) L

theorem term_eq (q r : Nat) (caps : List Nat) (i : Nat) (hi : i < 34) (L : List (Nat × Nat))
    (hc : mainChk i (partialW 0 q r caps i) (partialW 320 q r caps i) L = true)
    (h col : Nat) (hh : h < 8) (hcol : col < 21) :
    (if min i CUT ≤ h then ceildiv (partialRef q r caps i (h - min i CUT) col) (FAR * NEAR * T ^ i) else 0) =
      look (21 * h + col) L := by
  unfold mainChk at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  obtain ⟨hS, hv⟩ := hc
  rw [← hv h hh col hcol]
  unfold termP
  by_cases hm : min i CUT ≤ h
  · rw [if_pos hm, if_pos hm]
    have ht : 21 * (h - min i CUT) + col < 168 := by omega
    rw [partial_field 320 q r caps i hi hS _ ht]
    have e1 : (21 * (h - min i CUT) + col) / 21 = h - min i CUT := by omega
    have e2 : (21 * (h - min i CUT) + col) % 21 = col := by omega
    rw [e1, e2]
  · rw [if_neg hm, if_neg hm]

/-- `mainH` at `q = 29` from the checked literals of the 30 values of `i`. -/
theorem mainH_eq (r : Nat) (caps : List Nat) (lit : Nat → List (Nat × Nat))
    (hc : ∀ i < 30, mainChk i (partialW 0 29 r caps i) (partialW 320 29 r caps i) (lit i) = true)
    (h col : Nat) (hh : h < 8) (hcol : col < 21) :
    mainH 29 r caps h col = ((List.range 30).map fun i => look (21 * h + col) (lit i)).sum := by
  unfold mainH
  rw [show 1 + min 29 33 = 30 by decide]
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  have hi := List.mem_range.mp hi
  exact term_eq 29 r caps i (by omega) (lit i) (hc i hi) h col hh hcol

end Uniform2752RetainedFrontMain
