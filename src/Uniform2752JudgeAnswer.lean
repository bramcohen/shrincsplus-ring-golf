import Uniform2752OrderAgrees
import Uniform2752StartCounts
import Uniform2752SignerTables

/-! Statement and proofs; built by the lead before landing.

`Uniform2752.ScreenedJudge.rankLink_of_agrees` is about `accepts l r` at a bare RANK `r`.
The loop judge `judge l t` is applied to an ANSWER `a : BitVec 256`. This file is the step between
them, for layers `l < 2`, where the old signer tables and the 2,752 tables agree.

In plain words: `decodeHWots l a` reads the low 144 bits `x = hWotsX a`. It accepts when
`x < K_HIT_144 * htCarryT l * N_HTX l`; the rank is `x % N_HTX l` and the carry is
`x / N_HTX l % htCarryT l`. For `l < 2` we have `N_HTX l = nHtx l` (`StartCounts.N_HTX_eq_newNX`)
and `htCarryT l = carryT l` (`SignerTables.old_tables_agree_low`). So:

* `judge_ok_iff`: `(judge l t).ok a` holds iff `x` is under the cutoff
  `K_HIT_144 * carryT l * nHtx l`, the carry `x / nHtx l % carryT l` equals `t`, and
  `accepts l (x % nHtx l)`.
* `judge_bad_iff`: the same with `¬ accepts` (a counted refusal).
* `judge_ok_iff_screened`: with `OrderAgrees l` (landed for `l = 0, 1`), the last conjunct is
  `Screened (unrank (layer l) (x % nHtx l))`.

The DecoderLink structure of `Uniform2752SearchLink` is not used: it is a hypothesis form and
nothing is proved about it. The step is proved here directly by unfolding `decodeHWots`.
No hypothesis remains. Layers 2 and 3 are not covered (`N_HTX`, `htCarryT` differ there). -/

set_option autoImplicit false

namespace Uniform2752.JudgeAnswer

open Alias29.Images.FieldTree.Sr (hWotsX decodeHWots decodeHWotsTarget K_HIT_144 N_HTX)

/-- Old and new carry modulus agree below layer 2. -/
theorem htCarryT_eq_carryT {l : ℕ} (hl : l < 2) :
    Alias29.Images.FieldTree.Pre.htCarryT l = Uniform2752.SignerTables.carryT l := by
  have h := Uniform2752.SignerTables.old_tables_agree_low
  interval_cases l
  · exact h.2.2.1
  · exact h.2.2.2

/-- Old and new word count agree below layer 2. -/
theorem N_HTX_eq_nHtx {l : ℕ} (hl : l < 2) : N_HTX l = Uniform2752.SignerTables.nHtx l :=
  Uniform2752.StartCounts.N_HTX_eq_newNX hl

/-- The target-carry decoder on an answer, at layers below 2, in the 2,752 tables. -/
theorem decodeTarget_eq {l : ℕ} (hl : l < 2) (t : ℕ) (a : BitVec 256) :
    decodeHWotsTarget l t a =
      if hWotsX a < K_HIT_144 * Uniform2752.SignerTables.carryT l * Uniform2752.SignerTables.nHtx l ∧
          hWotsX a / Uniform2752.SignerTables.nHtx l % Uniform2752.SignerTables.carryT l = t then
        some (Alias29.Images.FieldTree.Sr.unrankWots l (hWotsX a % Uniform2752.SignerTables.nHtx l))
      else none := by
  have hN := N_HTX_eq_nHtx hl
  have hC := htCarryT_eq_carryT hl
  unfold decodeHWotsTarget decodeHWots
  rw [hN, hC]
  by_cases h1 : hWotsX a <
      K_HIT_144 * Uniform2752.SignerTables.carryT l * Uniform2752.SignerTables.nHtx l
  · by_cases h2 : hWotsX a / Uniform2752.SignerTables.nHtx l %
        Uniform2752.SignerTables.carryT l = t
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

/-- **Statement.** For `l < 2`, the judge accepts an answer `a` exactly when the low 144 bits `x`
are under the cutoff, the carry equals `t`, and the decoded rank `x % nHtx l` is accepted. -/
theorem judge_ok_iff {l : ℕ} (hl : l < 2) (t : ℕ) (a : BitVec 256) :
    (Uniform2752.ScreenedJudge.judge l t).ok a = true ↔
      (hWotsX a < K_HIT_144 * Uniform2752.SignerTables.carryT l * Uniform2752.SignerTables.nHtx l ∧
        hWotsX a / Uniform2752.SignerTables.nHtx l % Uniform2752.SignerTables.carryT l = t) ∧
      Uniform2752.ScreenedJudge.accepts l (hWotsX a % Uniform2752.SignerTables.nHtx l) := by
  rw [Uniform2752.ScreenedJudge.judge_ok, decodeTarget_eq hl]
  by_cases h : hWotsX a <
        K_HIT_144 * Uniform2752.SignerTables.carryT l * Uniform2752.SignerTables.nHtx l ∧
      hWotsX a / Uniform2752.SignerTables.nHtx l % Uniform2752.SignerTables.carryT l = t
  · rw [if_pos h, Option.any_some]
    exact ⟨fun hh => ⟨h, hh⟩, fun hh => hh.2⟩
  · rw [if_neg h, Option.any_none]
    constructor
    · intro hh
      exact absurd hh (by simp)
    · intro hh
      exact absurd hh.1 h

/-- The refused (counted) answers: right carry and cutoff, rank not accepted. -/
theorem judge_bad_iff {l : ℕ} (hl : l < 2) (t : ℕ) (a : BitVec 256) :
    (Uniform2752.ScreenedJudge.judge l t).bad a = true ↔
      (hWotsX a < K_HIT_144 * Uniform2752.SignerTables.carryT l * Uniform2752.SignerTables.nHtx l ∧
        hWotsX a / Uniform2752.SignerTables.nHtx l % Uniform2752.SignerTables.carryT l = t) ∧
      ¬ Uniform2752.ScreenedJudge.accepts l (hWotsX a % Uniform2752.SignerTables.nHtx l) := by
  rw [Uniform2752.ScreenedJudge.judge_bad, decodeTarget_eq hl]
  by_cases h : hWotsX a <
        K_HIT_144 * Uniform2752.SignerTables.carryT l * Uniform2752.SignerTables.nHtx l ∧
      hWotsX a / Uniform2752.SignerTables.nHtx l % Uniform2752.SignerTables.carryT l = t
  · rw [if_pos h, Option.any_some]
    unfold Uniform2752.ScreenedJudge.accepts
    constructor
    · intro hh
      refine ⟨h, fun hacc => ?_⟩
      rw [hacc] at hh
      exact nomatch hh
    · intro hh
      cases hs : Uniform2752.ScreenedJudge.screenOK l
          (Alias29.Images.FieldTree.Sr.unrankWots l
            (hWotsX a % Uniform2752.SignerTables.nHtx l))
      · rfl
      · exact absurd hs hh.2
  · rw [if_neg h, Option.any_none]
    constructor
    · intro hh
      exact absurd hh (by simp)
    · intro hh
      exact absurd hh.1 h

/-- `OrderAgrees l` for `l < 2`, from the landed proofs. -/
theorem orderAgrees_lt {l : ℕ} (hl : l < 2) : Uniform2752.ScreenedJudge.OrderAgrees l := by
  interval_cases l
  · exact Uniform2752.OrderAgrees.orderAgrees_zero
  · exact Uniform2752.OrderAgrees.orderAgrees_one

/-- The judge on an answer, in terms of the proved unranking: below the cutoff the rank
`x % nHtx l` is below `words.card`, so `rankLink_of_agrees` applies. -/
theorem judge_ok_iff_screened {l : ℕ} (hl : l < 2) (t : ℕ) (a : BitVec 256) :
    (Uniform2752.ScreenedJudge.judge l t).ok a = true ↔
      (hWotsX a < K_HIT_144 * Uniform2752.SignerTables.carryT l * Uniform2752.SignerTables.nHtx l ∧
        hWotsX a / Uniform2752.SignerTables.nHtx l % Uniform2752.SignerTables.carryT l = t) ∧
      (Uniform2752.CountScreen.layer l).Screened
        (Uniform2752.CountScreen.unrank (Uniform2752.CountScreen.layer l)
          (hWotsX a % Uniform2752.SignerTables.nHtx l)) := by
  rw [judge_ok_iff hl]
  constructor
  · rintro ⟨hc, hacc⟩
    have hpos : 0 < Uniform2752.SignerTables.nHtx l := by
      rcases Nat.eq_zero_or_pos (Uniform2752.SignerTables.nHtx l) with h0 | h0
      · exfalso
        have := hc.1
        rw [h0, Nat.mul_zero] at this
        exact Nat.not_lt_zero _ this
      · exact h0
    have hr : hWotsX a % Uniform2752.SignerTables.nHtx l <
        (Uniform2752.CountScreen.layer l).words.card := by
      rw [Uniform2752.SignerTables.nHtx_card (by omega)]
      exact Nat.mod_lt _ hpos
    exact ⟨hc, (Uniform2752.ScreenedJudge.rankLinkScreened_of_agrees (orderAgrees_lt hl) _ hr).mp hacc⟩
  · rintro ⟨hc, hs⟩
    have hpos : 0 < Uniform2752.SignerTables.nHtx l := by
      rcases Nat.eq_zero_or_pos (Uniform2752.SignerTables.nHtx l) with h0 | h0
      · exfalso
        have := hc.1
        rw [h0, Nat.mul_zero] at this
        exact Nat.not_lt_zero _ this
      · exact h0
    have hr : hWotsX a % Uniform2752.SignerTables.nHtx l <
        (Uniform2752.CountScreen.layer l).words.card := by
      rw [Uniform2752.SignerTables.nHtx_card (by omega)]
      exact Nat.mod_lt _ hpos
    exact ⟨hc, (Uniform2752.ScreenedJudge.rankLinkScreened_of_agrees (orderAgrees_lt hl) _ hr).mpr hs⟩

#print axioms htCarryT_eq_carryT
#print axioms N_HTX_eq_nHtx
#print axioms decodeTarget_eq
#print axioms judge_ok_iff
#print axioms judge_bad_iff
#print axioms orderAgrees_lt
#print axioms judge_ok_iff_screened
end Uniform2752.JudgeAnswer
