import Uniform2752CarryPath
import Uniform2752SearchJudge

/-! Statement and proofs; built by the lead before landing.

The decoder `Uniform2752.CountScreen.Draw.accept` with the screened test
`Uniform2752.CarryPath.strict l` (that is `fun w => decide ((layer l).Screened w)`) and the loop
judge `Uniform2752.JudgeAll.judgeAll l c` accept exactly the same answers, for every `l < 4`
and every target `c` (no hypothesis on `c`, and no restriction on the 256-bit answer `a`).

* `hWotsX_eq`: `hWotsX a = a.toNat % 2^144` (the low 144 bits), from `Draw.read_eq`, `read_toNat`.
* `accept_strict_eq_ok`: `Draw.accept l c (strict l) a = (judgeAll l c).ok a` (equality of `Bool`s).
* `mem_offered_iff`, `mem_selected_iff`: membership of `a` in `CarryPath.offered l c` /
  `CarryPath.selected l c`, in the shape of `judgeAll_ok_iff`.
* `bad_iff_offered_sdiff_selected`: `(judgeAll l c).bad a = true ↔ a ∈ offered l c \ selected l c`.

Where the two could differ, and do not: the cutoff is `hits * newCT l * newNX l` on one side
(`Draw.cutoff`) and `K_HIT_144 * carryT l * nHtx l` on the other, equal by `hits_eq`,
`carryT_eq_newCT` and `nHtx = newNX` (definitional); the test is strict `<` on both sides; the
carry is `x / nX % newCT` on both sides; the rank is `x % nX` on both sides; the word is
`unrank (layer l)` of that rank on both sides. A target `c ≥ newCT l` is not accepted by either side (no answer is accepted); this is not a refusal
counted toward the 14 of the judge.
Nothing is stated for `l ≥ 4`. -/

set_option autoImplicit false

namespace Uniform2752.DrawJudge

open Alias29.Images.FieldTree.Sr (hWotsX K_HIT_144)
open Uniform2752.CountScreen (layer newCT unrank selectedDraws allDraws)

theorem hWotsX_eq (a : BitVec 256) : hWotsX a = a.toNat % 2 ^ 144 := by
  have h := Uniform2752.CountScreen.Draw.read_toNat a
  rw [Uniform2752.CountScreen.Draw.read_eq] at h
  exact h

theorem mem_offered_iff {l : ℕ} (hl : l < 4) (c : ℕ) (a : BitVec 256) :
    a ∈ Uniform2752.CarryPath.offered l c ↔
      (hWotsX a < K_HIT_144 * Uniform2752.SignerTables.carryT l * Uniform2752.SignerTables.nHtx l ∧
        hWotsX a / Uniform2752.SignerTables.nHtx l % Uniform2752.SignerTables.carryT l = c) := by
  unfold Uniform2752.CarryPath.offered
  rw [Finset.mem_filter]
  refine (and_iff_right (Finset.mem_univ a)).trans ?_
  rw [Uniform2752.CountScreen.Draw.offer_iff hl c a, ← hWotsX_eq a]
  exact Uniform2752.SearchJudge.mem_allDraws_iff hl c a

theorem mem_selected_iff {l : ℕ} (hl : l < 4) (c : ℕ) (a : BitVec 256) :
    a ∈ Uniform2752.CarryPath.selected l c ↔
      (hWotsX a < K_HIT_144 * Uniform2752.SignerTables.carryT l * Uniform2752.SignerTables.nHtx l ∧
        hWotsX a / Uniform2752.SignerTables.nHtx l % Uniform2752.SignerTables.carryT l = c) ∧
      (layer l).Screened (unrank (layer l) (hWotsX a % Uniform2752.SignerTables.nHtx l)) := by
  unfold Uniform2752.CarryPath.selected
  rw [Finset.mem_filter]
  refine (and_iff_right (Finset.mem_univ a)).trans ?_
  have h : Uniform2752.CountScreen.Draw.accept l c (Uniform2752.CarryPath.strict l) a = true ↔
      a.toNat % 2 ^ 144 ∈ selectedDraws (layer l) (newCT l) c :=
    Uniform2752.CountScreen.Draw.selected_iff hl c a
  rw [h, ← hWotsX_eq a]
  exact Uniform2752.SearchJudge.mem_selectedDraws_iff hl c a

/-- The decoder with the screened test and the loop judge accept the same answers. -/
theorem accept_strict_eq_ok {l : ℕ} (hl : l < 4) (c : ℕ) (a : BitVec 256) :
    Uniform2752.CountScreen.Draw.accept l c (Uniform2752.CarryPath.strict l) a =
      (Uniform2752.JudgeAll.judgeAll l c).ok a := by
  refine Bool.eq_iff_iff.mpr ?_
  have h : Uniform2752.CountScreen.Draw.accept l c (Uniform2752.CarryPath.strict l) a = true ↔
      a.toNat % 2 ^ 144 ∈ selectedDraws (layer l) (newCT l) c :=
    Uniform2752.CountScreen.Draw.selected_iff hl c a
  rw [h, ← hWotsX_eq a, Uniform2752.SearchJudge.mem_selectedDraws_iff hl c a]
  exact (Uniform2752.JudgeAll.judgeAll_ok_iff hl c a).symm

/-- The refused answers of the judge are the offered answers that are not selected. -/
theorem bad_iff_offered_sdiff_selected {l : ℕ} (hl : l < 4) (c : ℕ) (a : BitVec 256) :
    (Uniform2752.JudgeAll.judgeAll l c).bad a = true ↔
      a ∈ Uniform2752.CarryPath.offered l c \ Uniform2752.CarryPath.selected l c := by
  rw [Uniform2752.JudgeAll.judgeAll_bad_iff hl c a, Finset.mem_sdiff,
    mem_offered_iff hl c a, mem_selected_iff hl c a]
  constructor
  · rintro ⟨hc, hn⟩
    exact ⟨hc, fun h => hn h.2⟩
  · rintro ⟨hc, hn⟩
    exact ⟨hc, fun hs => hn ⟨hc, hs⟩⟩

#print axioms hWotsX_eq
#print axioms mem_offered_iff
#print axioms mem_selected_iff
#print axioms accept_strict_eq_ok
#print axioms bad_iff_offered_sdiff_selected
end Uniform2752.DrawJudge
