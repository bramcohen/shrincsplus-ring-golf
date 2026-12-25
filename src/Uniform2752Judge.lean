import Uniform2752JudgeAnswer
import Uniform2752JudgeAnswer23
import Uniform2752Unrank3

/-! Statement and proofs; built by the lead before landing.

One judge for all four layers, and one theorem, with no hypothesis.

`judgeAll l t` is `Uniform2752.ScreenedJudge.judge l t` for `l < 2` and
`Uniform2752.JudgeAnswer23.judge2752 l t` otherwise. (`judge2752` is not extended to `l < 2`: its
decoder at `l < 2` is `OrderAgrees2.unrankWots2752`, which is a different function from the old
`unrankWots`, so the agreement is not a plain unfolding. The case split is what is proved.)

* `judgeAll_ok_iff`: for `l < 4`, `(judgeAll l t).ok a = true` iff `x = hWotsX a` is under the
  cutoff `K_HIT_144 * carryT l * nHtx l`, the carry `x / nHtx l % carryT l` equals `t`, and
  `Screened (unrank (layer l) (x % nHtx l))`.
* `judgeAll_bad_iff`: the same with `¬ Screened` (a counted refusal).
* `orderAgrees3`: `OrderAgrees3` from `Uniform2752.Unrank3.decode3_eq`, the link
  `wordOf l (List.ofFn w) = w` (`wordOf_ofFn`) and `unrank (layer 3) = Rank.decode ..` (by `rfl`
  after unfolding `unrank`, `layer`, `row`, `newV`). -/

set_option autoImplicit false

namespace Uniform2752.JudgeAll

open Alias29.Images.FieldTree.Sr (hWotsX K_HIT_144 Judge)

/-- The loop judge of the 2,752 rows at layer `l` and carry `t`. -/
def judgeAll (l t : ℕ) : Judge :=
  if l < 2 then Uniform2752.ScreenedJudge.judge l t
  else Uniform2752.JudgeAnswer23.judge2752 l t

/-- The ranks `judgeAll l` accepts. -/
def AcceptsAll (l r : ℕ) : Prop :=
  if l < 2 then Uniform2752.ScreenedJudge.accepts l r
  else Uniform2752.JudgeAnswer23.accepts2752 l r

/-- Abstract form (any length `n`), so that `simp` never unfolds `List.ofFn` over `plain + 9`. -/
theorem getD_ofFn_abs {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :
    (List.ofFn w).getD i.val 0 = w i := by
  have hlen : i.val < (List.ofFn w).length := by
    rw [List.length_ofFn]
    exact i.isLt
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_ofFn]

/-- Reading the digits of `List.ofFn w` as a word gives back `w`. -/
theorem wordOf_ofFn (l : ℕ) (w : (Uniform2752.CountScreen.layer l).Word) :
    Uniform2752.ScreenedJudge.wordOf l (List.ofFn w) = w := by
  funext i
  exact getD_ofFn_abs w i

/-- `OrderAgrees3` (named hypothesis of `JudgeAnswer23`), proved. -/
theorem orderAgrees3 : Uniform2752.JudgeAnswer23.OrderAgrees3 := by
  intro r hr
  have hr' : r < (Uniform2752.Rank.words (Uniform2752.CountScreen.layer 3).widths
      (Uniform2752.CountScreen.newV 3)).card := hr
  have h := Uniform2752.Unrank3.decode3_eq r hr'
  have e : Uniform2752.ScreenedJudge.wordOf 3
      (List.ofFn (Uniform2752.Rank.decode (Uniform2752.CountScreen.layer 3).widths
        (Uniform2752.CountScreen.newV 3) r)) =
      Uniform2752.Rank.decode (Uniform2752.CountScreen.layer 3).widths
        (Uniform2752.CountScreen.newV 3) r :=
    wordOf_ofFn 3 _
  rw [← h]
  exact e

theorem pos_of_cutoff {x k c n : ℕ} (h : x < k * c * n) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · exfalso
    rw [h0, Nat.mul_zero] at h
    exact Nat.not_lt_zero _ h
  · exact h0

/-- `judgeAll` unfolded, with `AcceptsAll`. -/
theorem judgeAll_ok_acc {l : ℕ} (hl : l < 4) (t : ℕ) (a : BitVec 256) :
    (judgeAll l t).ok a = true ↔
      (hWotsX a < K_HIT_144 * Uniform2752.SignerTables.carryT l * Uniform2752.SignerTables.nHtx l ∧
        hWotsX a / Uniform2752.SignerTables.nHtx l % Uniform2752.SignerTables.carryT l = t) ∧
      AcceptsAll l (hWotsX a % Uniform2752.SignerTables.nHtx l) := by
  by_cases h : l < 2
  · simp only [judgeAll, AcceptsAll, if_pos h]
    exact Uniform2752.JudgeAnswer.judge_ok_iff h t a
  · have h23 : l = 2 ∨ l = 3 := by omega
    simp only [judgeAll, AcceptsAll, if_neg h]
    exact Uniform2752.JudgeAnswer23.judge_ok_iff_2752 h23 t a

theorem judgeAll_bad_acc {l : ℕ} (hl : l < 4) (t : ℕ) (a : BitVec 256) :
    (judgeAll l t).bad a = true ↔
      (hWotsX a < K_HIT_144 * Uniform2752.SignerTables.carryT l * Uniform2752.SignerTables.nHtx l ∧
        hWotsX a / Uniform2752.SignerTables.nHtx l % Uniform2752.SignerTables.carryT l = t) ∧
      ¬ AcceptsAll l (hWotsX a % Uniform2752.SignerTables.nHtx l) := by
  by_cases h : l < 2
  · simp only [judgeAll, AcceptsAll, if_pos h]
    exact Uniform2752.JudgeAnswer.judge_bad_iff h t a
  · have h23 : l = 2 ∨ l = 3 := by omega
    simp only [judgeAll, AcceptsAll, if_neg h]
    exact Uniform2752.JudgeAnswer23.judge_bad_iff_2752 h23 t a

/-- Accepted ranks are the screened ranks, below the card. No hypothesis. -/
theorem acceptsAll_iff {l : ℕ} (hl : l < 4) {r : ℕ}
    (hr : r < (Uniform2752.CountScreen.layer l).words.card) :
    AcceptsAll l r ↔
      (Uniform2752.CountScreen.layer l).Screened
        (Uniform2752.CountScreen.unrank (Uniform2752.CountScreen.layer l) r) := by
  by_cases h : l < 2
  · simp only [AcceptsAll, if_pos h]
    exact Uniform2752.ScreenedJudge.rankLinkScreened_of_agrees
      (Uniform2752.JudgeAnswer.orderAgrees_lt h) r hr
  · have h23 : l = 2 ∨ l = 3 := by omega
    simp only [AcceptsAll, if_neg h]
    have hA : Uniform2752.JudgeAnswer23.Agrees2752 l :=
      Uniform2752.JudgeAnswer23.agrees2752_of h23 (fun h3 => by subst h3; exact orderAgrees3)
    have e := hA r hr
    unfold Uniform2752.JudgeAnswer23.accepts2752 Uniform2752.ScreenedJudge.screenOK
    rw [decide_eq_true_eq, e]

theorem mod_lt_card {l : ℕ} (hl : l < 4) {x : ℕ} (hpos : 0 < Uniform2752.SignerTables.nHtx l) :
    x % Uniform2752.SignerTables.nHtx l < (Uniform2752.CountScreen.layer l).words.card := by
  rw [Uniform2752.SignerTables.nHtx_card hl]
  exact Nat.mod_lt _ hpos

/-- **Statement.** One theorem for all layers `l < 4`, no hypothesis. -/
theorem judgeAll_ok_iff {l : ℕ} (hl : l < 4) (t : ℕ) (a : BitVec 256) :
    (judgeAll l t).ok a = true ↔
      (hWotsX a < K_HIT_144 * Uniform2752.SignerTables.carryT l * Uniform2752.SignerTables.nHtx l ∧
        hWotsX a / Uniform2752.SignerTables.nHtx l % Uniform2752.SignerTables.carryT l = t) ∧
      (Uniform2752.CountScreen.layer l).Screened
        (Uniform2752.CountScreen.unrank (Uniform2752.CountScreen.layer l)
          (hWotsX a % Uniform2752.SignerTables.nHtx l)) := by
  rw [judgeAll_ok_acc hl]
  constructor
  · rintro ⟨hc, hacc⟩
    exact ⟨hc, (acceptsAll_iff hl (mod_lt_card hl (pos_of_cutoff hc.1))).mp hacc⟩
  · rintro ⟨hc, hs⟩
    exact ⟨hc, (acceptsAll_iff hl (mod_lt_card hl (pos_of_cutoff hc.1))).mpr hs⟩

/-- The refused (counted) answers: right carry and cutoff, rank not screened. -/
theorem judgeAll_bad_iff {l : ℕ} (hl : l < 4) (t : ℕ) (a : BitVec 256) :
    (judgeAll l t).bad a = true ↔
      (hWotsX a < K_HIT_144 * Uniform2752.SignerTables.carryT l * Uniform2752.SignerTables.nHtx l ∧
        hWotsX a / Uniform2752.SignerTables.nHtx l % Uniform2752.SignerTables.carryT l = t) ∧
      ¬ (Uniform2752.CountScreen.layer l).Screened
        (Uniform2752.CountScreen.unrank (Uniform2752.CountScreen.layer l)
          (hWotsX a % Uniform2752.SignerTables.nHtx l)) := by
  rw [judgeAll_bad_acc hl]
  constructor
  · rintro ⟨hc, hn⟩
    exact ⟨hc, fun hs =>
      hn ((acceptsAll_iff hl (mod_lt_card hl (pos_of_cutoff hc.1))).mpr hs)⟩
  · rintro ⟨hc, hn⟩
    exact ⟨hc, fun hacc =>
      hn ((acceptsAll_iff hl (mod_lt_card hl (pos_of_cutoff hc.1))).mp hacc)⟩

#print axioms getD_ofFn_abs
#print axioms wordOf_ofFn
#print axioms orderAgrees3
#print axioms judgeAll_ok_acc
#print axioms judgeAll_bad_acc
#print axioms acceptsAll_iff
#print axioms judgeAll_ok_iff
#print axioms judgeAll_bad_iff
end Uniform2752.JudgeAll
