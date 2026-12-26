import Uniform2752ScreenCensus
import VerificationLeafPacket

/-! Statement and proofs; built by the lead before landing.

Pure combinatorics for the 11+3 policy and the 7-slot classifier.
* `wots_strict_step_of_ne`: two ranked words of one layer have the same digit
  sum, so a different word is strictly smaller somewhere, and a smaller digit
  is a strictly larger start (every digit is below its width).
* `screened_zero_starts_le_two`: a screened ranked word has at most two
  digits starting at 0.
* `leaf_again_unique_pred`: the repeat call of a leaf determines the layer,
  tree, leaf and first answer of the call it repeats (its header carries the
  layer and leaf, word 1 the tree, words 2 to 5 the answer).
The hypotheses are jointly satisfiable: every rank below `newNX l` is a
valid word (`unrank_ok`), and packets are arbitrary. The header-class
disjointness of the plan (`classifyQuery`) is not in this file. -/

namespace Alias29.U2752.SecurityCombinatorics
open Uniform2752.CountScreen Alias29.U2752.LeafDispatch Finset

theorem wots_strict_step_of_ne {l r r_star : ℕ} (hl : l < 4)
    (hr : r < newNX l) (hrs : r_star < newNX l) (hne : r_star ≠ r) :
    let w := unrank (layer l) r
    let w_star := unrank (layer l) r_star
    ∃ j, w j < w_star j ∧ (layer l).start w_star j < (layer l).start w j := by
  intro w w_star
  have h1 : (∀ j, w j < (layer l).widths j) ∧ (∑ j, w j) = newV l ∧
      rank (layer l) w = r := unrank_ok hl hr
  have h2 : (∀ j, w_star j < (layer l).widths j) ∧ (∑ j, w_star j) = newV l ∧
      rank (layer l) w_star = r_star := unrank_ok hl hrs
  obtain ⟨hb, hs, hrk⟩ := h1
  obtain ⟨hb', hs', hrk'⟩ := h2
  have hwne : w ≠ w_star := by
    intro h
    have e := congrArg (rank (layer l)) h
    exact hne (hrk'.symm.trans (e.symm.trans hrk))
  by_contra hno
  push_neg at hno
  have hle : ∀ j, w_star j ≤ w j := by
    intro j
    by_contra hj
    push_neg at hj
    have h3 := hno j hj
    have e1 : (layer l).start w_star j = (layer l).widths j - 1 - w_star j := rfl
    have e2 : (layer l).start w j = (layer l).widths j - 1 - w j := rfl
    have h4 := hb' j
    omega
  have hall := (Finset.sum_eq_sum_iff_of_le fun j _ => hle j).mp (hs'.trans hs.symm)
  exact hwne (funext fun j => (hall j (Finset.mem_univ j)).symm)

theorem screened_zero_starts_le_two {l r : ℕ} (hl : l < 4) (hr : r < newNX l)
    (hs : (layer l).Screened (unrank (layer l) r)) :
    (Finset.univ.filter fun j => (layer l).start (unrank (layer l) r) j = 0).card ≤ 2 :=
  ((screened_iff hl (newV l) _).mp hs).2.2

theorem piece_eq {a b : BitVec 256} (s i : ℕ) (hs : i - s < 64) (his : s ≤ i)
    (h : a.extractLsb' s 64 = b.extractLsb' s 64) : a.getLsbD i = b.getLsbD i := by
  have h' := congrArg (fun x => x.getLsbD (i - s)) h
  simp only [BitVec.getLsbD_extractLsb', decide_eq_true hs, Bool.true_and] at h'
  rwa [Nat.add_sub_cancel' his] at h'

theorem leaf_again_unique_pred {p₁ p₂ : LeafDispatch.Packet} {a₁ a₂ : LeafDispatch.Answer}
    (heq : p₁.again a₁ = p₂.again a₂) :
    p₁.layer = p₂.layer ∧ p₁.tree = p₂.tree ∧ p₁.leaf = p₂.leaf ∧ a₁ = a₂ := by
  have h0 : BitVec.ofNat 64 (p₁.head + 2048) = BitVec.ofNat 64 (p₂.head + 2048) :=
    congrFun heq 0
  have h1 : p₁.tree = p₂.tree := congrFun heq 1
  have h2 : a₁.extractLsb' 0 64 = a₂.extractLsb' 0 64 := congrFun heq 2
  have h3 : a₁.extractLsb' 64 64 = a₂.extractLsb' 64 64 := congrFun heq 3
  have h4 : a₁.extractLsb' 128 64 = a₂.extractLsb' 128 64 := congrFun heq 4
  have h5 : a₁.extractLsb' 192 64 = a₂.extractLsb' 192 64 := congrFun heq 5
  have n0 := congrArg BitVec.toNat h0
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at n0
  simp only [Packet.head] at n0
  have b1 := p₁.layer.isLt
  have b2 := p₂.layer.isLt
  have b3 := p₁.leaf.isLt
  have b4 := p₂.leaf.isLt
  refine ⟨Fin.ext (by omega), h1, Fin.ext (by omega), ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases c0 : i < 64
  · exact piece_eq 0 i (by omega) (by omega) h2
  by_cases c1 : i < 128
  · exact piece_eq 64 i (by omega) (by omega) h3
  by_cases c2 : i < 192
  · exact piece_eq 128 i (by omega) (by omega) h4
  · exact piece_eq 192 i (by omega) (by omega) h5

#print axioms wots_strict_step_of_ne
#print axioms screened_zero_starts_le_two
#print axioms leaf_again_unique_pred
end Alias29.U2752.SecurityCombinatorics
