import Uniform2752Judge
import Uniform2752SearchLink

/-! Statement and proofs; built by the lead before landing.

`Uniform2752SearchLink` states `DecoderLink` and `RankLink` as hypothesis forms. Here both are
proved for `Uniform2752.JudgeAll.judgeAll` and its accepted ranks `AcceptsAll`, for every `l < 4`,
from `Uniform2752.JudgeAll.judgeAll_ok_acc` / `judgeAll_bad_acc` / `acceptsAll_iff`:

* `decoderLink l c`: `Uniform2752.Draft.DecoderLink l c (judgeAll l c)`. The answers accepted
  (refused) by the judge are those whose low 144 bits lie in `selectedDraws` (`allDraws \ selectedDraws`),
  using `Rates.hits = K_HIT_144`, `newCT l = carryT l`, `words.card = nHtx l`, `hWotsX a < 2^144`.
* `rankLink l`: `Uniform2752.Draft.RankLink l (AcceptsAll l)`.
* `search_link_judgeAll`: the three together with the bound of `search_link`; the only hypothesis
  is `Uniform2752.Draft.LoopModel l c fail_prob`, the independent-draw model of the loop. -/

set_option autoImplicit false

namespace Uniform2752.SearchJudge

open Alias29.Images.FieldTree.Sr (hWotsX K_HIT_144)
open Uniform2752.CountScreen (layer newCT selectedDraws allDraws unrank)
open Uniform2752.JudgeAll (judgeAll AcceptsAll)

theorem hits_eq : Uniform2753.CountScreen.Rates.hits = K_HIT_144 := by
  first
  | (unfold Uniform2753.CountScreen.Rates.hits K_HIT_144; norm_num)
  | decide +kernel

theorem hWotsX_lt (a : BitVec 256) : hWotsX a < 2 ^ 144 := by
  unfold hWotsX
  exact BitVec.isLt _

/-- Membership in `allDraws`: cutoff and carry. -/
theorem mem_allDraws_iff {l : ℕ} (hl : l < 4) (c : ℕ) (a : BitVec 256) :
    hWotsX a ∈ allDraws (layer l) (newCT l) c ↔
      (hWotsX a < K_HIT_144 * Uniform2752.SignerTables.carryT l * Uniform2752.SignerTables.nHtx l ∧
        hWotsX a / Uniform2752.SignerTables.nHtx l % Uniform2752.SignerTables.carryT l = c) := by
  have hcard := Uniform2752.SignerTables.nHtx_card hl
  have hct := Uniform2752.SignerTables.carryT_eq_newCT hl
  simp only [allDraws, Uniform2753.CountScreen.draws, Finset.mem_filter, Finset.mem_range, hcard,
    ← hct, hits_eq]
  constructor
  · rintro ⟨_, h1, h2, _⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hWotsX_lt a, h1, h2,
      Nat.mod_lt _ (Uniform2752.JudgeAll.pos_of_cutoff h1)⟩

/-- Membership in `selectedDraws`: cutoff, carry and screened rank. -/
theorem mem_selectedDraws_iff {l : ℕ} (hl : l < 4) (c : ℕ) (a : BitVec 256) :
    hWotsX a ∈ selectedDraws (layer l) (newCT l) c ↔
      (hWotsX a < K_HIT_144 * Uniform2752.SignerTables.carryT l * Uniform2752.SignerTables.nHtx l ∧
        hWotsX a / Uniform2752.SignerTables.nHtx l % Uniform2752.SignerTables.carryT l = c) ∧
      (layer l).Screened (unrank (layer l) (hWotsX a % Uniform2752.SignerTables.nHtx l)) := by
  have hcard := Uniform2752.SignerTables.nHtx_card hl
  have hct := Uniform2752.SignerTables.carryT_eq_newCT hl
  simp only [selectedDraws, Uniform2753.CountScreen.draws,
    Uniform2753.CountScreen.Row.goodRanks, Finset.mem_filter, Finset.mem_range, hcard,
    ← hct, hits_eq]
  constructor
  · rintro ⟨_, h1, h2, _, h4⟩
    exact ⟨⟨h1, h2⟩, h4⟩
  · rintro ⟨⟨h1, h2⟩, h4⟩
    exact ⟨hWotsX_lt a, h1, h2,
      Nat.mod_lt _ (Uniform2752.JudgeAll.pos_of_cutoff h1), h4⟩

/-- (L1) proved: the judge's accepted and refused answers are the draws. -/
theorem decoderLink {l : ℕ} (hl : l < 4) (c : ℕ) :
    Uniform2752.Draft.DecoderLink l c (judgeAll l c) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [Uniform2752.JudgeAll.judgeAll_ok_iff hl, mem_selectedDraws_iff hl]
  · rw [Uniform2752.JudgeAll.judgeAll_bad_iff hl, Finset.mem_sdiff, mem_allDraws_iff hl,
      mem_selectedDraws_iff hl]
    constructor
    · rintro ⟨hc, hn⟩
      exact ⟨hc, fun h => hn h.2⟩
    · rintro ⟨hc, hn⟩
      exact ⟨hc, fun hs => hn ⟨hc, hs⟩⟩

/-- (L2) proved: the accepted ranks are the screened ranks. -/
theorem rankLink {l : ℕ} (hl : l < 4) : Uniform2752.Draft.RankLink l (AcceptsAll l) :=
  fun _ hr => Uniform2752.JudgeAll.acceptsAll_iff hl hr

/-- The link for `judgeAll`: only the independent-draw model is a hypothesis. -/
theorem search_link_judgeAll {l c : ℕ} (hl : l < 4) (hc : c < newCT l) {fail_prob : ℚ}
    (model : Uniform2752.Draft.LoopModel l c fail_prob) :
    Uniform2752.Draft.DecoderLink l c (judgeAll l c) ∧
      Uniform2752.Draft.RankLink l (AcceptsAll l) ∧
      fail_prob ≤ ((Uniform2752.CountScreen.data l).share / 10000 : ℚ) /
        2 ^ Uniform2753.CountScreen.Rates.bits l :=
  ⟨decoderLink hl c, rankLink hl, Uniform2752.Draft.search_link hl hc model⟩

#print axioms hits_eq
#print axioms mem_allDraws_iff
#print axioms mem_selectedDraws_iff
#print axioms decoderLink
#print axioms rankLink
#print axioms search_link_judgeAll
end Uniform2752.SearchJudge
