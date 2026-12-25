import Uniform2752OrderAgrees2
import Uniform2752StartCounts
import Uniform2752SignerTables
import Uniform2752ScreenedJudge

/-! Statement and proofs; built by the lead before landing.

The loop judge on an ANSWER `a : BitVec 256`, at layers 2 and 3, with the 2,752 tables.

`Uniform2752.ScreenedJudge.judge l t` is built from `accU`, hence from `decodeHWots`, which reads
the OLD tables `N_HTX`, `htCarryT` and the OLD decoder `unrankWots`. At layers 2 and 3 these differ
from the 2,752 rows, so `judge` cannot be reused there. This file defines the 2,752 versions:

* `decoder2752 l r`: `unrankWots3 r` at layer 3, `OrderAgrees2.unrankWots2752 l r` otherwise;
* `decodeTarget2752 l a`: the cutoff test and the pair (rank, carry) of an answer;
* `judge2752 l t`: the judge, an `Alias29.Images.FieldTree.Sr.Judge`;
* `accepts2752 l r`: the screening test on the decoded digits.

Results:
* `judge_ok_iff_2752`, `judge_bad_iff_2752` (layers 2, 3): no hypothesis; plain unfolding.
* `judge_ok_iff_screened_2752`: with `Agrees2752 l`, the last conjunct is `Screened (unrank ..)`.
  `Agrees2752 2` is proved from `OrderAgrees2.orderAgrees2752_two`; at layer 3 it is the named
  hypothesis `OrderAgrees3`.
-/

set_option autoImplicit false

namespace Uniform2752.JudgeAnswer23

open Alias29.Images.FieldTree.Sr (hWotsX K_HIT_144 Judge)

/-- The decoder of the 2,752 rows: `unrankWots3` at layer 3, `unrankWots2752` below. -/
def decoder2752 (l r : ℕ) : List ℕ :=
  if l = 3 then Uniform2752.StartCounts.unrankWots3 r
  else Uniform2752.OrderAgrees2.unrankWots2752 l r

/-- The ranks the 2,752 judge accepts at layer `l`. -/
def accepts2752 (l r : ℕ) : Prop :=
  Uniform2752.ScreenedJudge.screenOK l (decoder2752 l r) = true

/-- The decoded (rank, carry) of an answer: with `x = hWotsX a`, below the cutoff
`K_HIT_144 * carryT l * nHtx l` it is `(x % nHtx l, x / nHtx l % carryT l)`, else `none`. -/
def decodeTarget2752 (l : ℕ) (a : BitVec 256) : Option (ℕ × ℕ) :=
  if hWotsX a < K_HIT_144 * Uniform2752.SignerTables.carryT l * Uniform2752.SignerTables.nHtx l
  then some (hWotsX a % Uniform2752.SignerTables.nHtx l,
    hWotsX a / Uniform2752.SignerTables.nHtx l % Uniform2752.SignerTables.carryT l)
  else none

/-- The 2,752 loop judge for layer `l` and carry `t`. -/
def judge2752 (l t : ℕ) : Judge :=
  ⟨fun a => (decodeTarget2752 l a).any fun p =>
      decide (p.2 = t) && Uniform2752.ScreenedJudge.screenOK l (decoder2752 l p.1),
   fun a => (decodeTarget2752 l a).any fun p =>
      decide (p.2 = t) && !(Uniform2752.ScreenedJudge.screenOK l (decoder2752 l p.1))⟩

/-- **Statement.** At layers 2 and 3 the judge accepts `a` iff `x = hWotsX a` is under the cutoff,
the carry is `t`, and the decoded rank `x % nHtx l` is accepted. -/
theorem judge_ok_iff_2752 {l : ℕ} (hl : l = 2 ∨ l = 3) (t : ℕ) (a : BitVec 256) :
    (judge2752 l t).ok a = true ↔
      (hWotsX a < K_HIT_144 * Uniform2752.SignerTables.carryT l * Uniform2752.SignerTables.nHtx l ∧
        hWotsX a / Uniform2752.SignerTables.nHtx l % Uniform2752.SignerTables.carryT l = t) ∧
      accepts2752 l (hWotsX a % Uniform2752.SignerTables.nHtx l) := by
  have _hl := hl
  unfold judge2752 accepts2752 decodeTarget2752
  by_cases h1 : hWotsX a <
      K_HIT_144 * Uniform2752.SignerTables.carryT l * Uniform2752.SignerTables.nHtx l
  · simp [h1]
  · simp [h1]

/-- The refused (counted) answers: right carry and cutoff, rank not accepted. -/
theorem judge_bad_iff_2752 {l : ℕ} (hl : l = 2 ∨ l = 3) (t : ℕ) (a : BitVec 256) :
    (judge2752 l t).bad a = true ↔
      (hWotsX a < K_HIT_144 * Uniform2752.SignerTables.carryT l * Uniform2752.SignerTables.nHtx l ∧
        hWotsX a / Uniform2752.SignerTables.nHtx l % Uniform2752.SignerTables.carryT l = t) ∧
      ¬ accepts2752 l (hWotsX a % Uniform2752.SignerTables.nHtx l) := by
  have _hl := hl
  unfold judge2752 accepts2752 decodeTarget2752
  by_cases h1 : hWotsX a <
      K_HIT_144 * Uniform2752.SignerTables.carryT l * Uniform2752.SignerTables.nHtx l
  · simp [h1]
  · simp [h1]

/-- The decoder of the 2,752 rows returns the proved unranking, for every rank below the card. -/
def Agrees2752 (l : ℕ) : Prop :=
  ∀ r < (Uniform2752.CountScreen.layer l).words.card,
    Uniform2752.ScreenedJudge.wordOf l (decoder2752 l r) =
      Uniform2752.CountScreen.unrank (Uniform2752.CountScreen.layer l) r

/-- **Hypothesis for layer 3** (`OrderAgrees3`): `unrankWots3` against the proved unranking of the
census row. It is discharged by `Uniform2752.Unrank3.decode3_eq`
(`List.ofFn (Rank.decode (layer 3).widths (newV 3) r) = unrankWots3 r` below the card) together with
the link `wordOf 3 (List.ofFn w) = w` and `unrank (layer 3) = Rank.decode ..`; `total3_eq` gives the
card. -/
def OrderAgrees3 : Prop :=
  ∀ r < (Uniform2752.CountScreen.layer 3).words.card,
    Uniform2752.ScreenedJudge.wordOf 3 (Uniform2752.StartCounts.unrankWots3 r) =
      Uniform2752.CountScreen.unrank (Uniform2752.CountScreen.layer 3) r

/-- Layer 2: from the landed `orderAgrees2752_two`. -/
theorem agrees2752_two : Agrees2752 2 := by
  intro r hr
  have h := Uniform2752.OrderAgrees2.orderAgrees2752_two r hr
  have hd : decoder2752 2 r = Uniform2752.OrderAgrees2.unrankWots2752 2 r := by
    unfold decoder2752
    rw [if_neg (by decide)]
  rw [hd]
  exact h

/-- Layer 3: from the named hypothesis. -/
theorem agrees2752_three (h3 : OrderAgrees3) : Agrees2752 3 := by
  intro r hr
  have hd : decoder2752 3 r = Uniform2752.StartCounts.unrankWots3 r := by
    unfold decoder2752
    rw [if_pos rfl]
  rw [hd]
  exact h3 r hr

theorem agrees2752_of {l : ℕ} (hl : l = 2 ∨ l = 3) (h3 : l = 3 → OrderAgrees3) : Agrees2752 l := by
  rcases hl with rfl | rfl
  · exact agrees2752_two
  · exact agrees2752_three (h3 rfl)

/-- The judge on an answer, in terms of the proved unranking. -/
theorem judge_ok_iff_screened_2752 {l : ℕ} (hl : l = 2 ∨ l = 3) (h3 : l = 3 → OrderAgrees3)
    (t : ℕ) (a : BitVec 256) :
    (judge2752 l t).ok a = true ↔
      (hWotsX a < K_HIT_144 * Uniform2752.SignerTables.carryT l * Uniform2752.SignerTables.nHtx l ∧
        hWotsX a / Uniform2752.SignerTables.nHtx l % Uniform2752.SignerTables.carryT l = t) ∧
      (Uniform2752.CountScreen.layer l).Screened
        (Uniform2752.CountScreen.unrank (Uniform2752.CountScreen.layer l)
          (hWotsX a % Uniform2752.SignerTables.nHtx l)) := by
  rw [judge_ok_iff_2752 hl]
  have hA := agrees2752_of hl h3
  have hl4 : l < 4 := by omega
  have hmod : ∀ x : ℕ, 0 < Uniform2752.SignerTables.nHtx l →
      x % Uniform2752.SignerTables.nHtx l < (Uniform2752.CountScreen.layer l).words.card := by
    intro x hpos
    rw [Uniform2752.SignerTables.nHtx_card hl4]
    exact Nat.mod_lt _ hpos
  constructor
  · rintro ⟨hc, hacc⟩
    have hpos : 0 < Uniform2752.SignerTables.nHtx l := by
      rcases Nat.eq_zero_or_pos (Uniform2752.SignerTables.nHtx l) with h0 | h0
      · exfalso
        have := hc.1
        rw [h0, Nat.mul_zero] at this
        exact Nat.not_lt_zero _ this
      · exact h0
    refine ⟨hc, ?_⟩
    have e := hA _ (hmod (hWotsX a) hpos)
    unfold accepts2752 Uniform2752.ScreenedJudge.screenOK at hacc
    rw [decide_eq_true_eq, e] at hacc
    exact hacc
  · rintro ⟨hc, hs⟩
    have hpos : 0 < Uniform2752.SignerTables.nHtx l := by
      rcases Nat.eq_zero_or_pos (Uniform2752.SignerTables.nHtx l) with h0 | h0
      · exfalso
        have := hc.1
        rw [h0, Nat.mul_zero] at this
        exact Nat.not_lt_zero _ this
      · exact h0
    refine ⟨hc, ?_⟩
    have e := hA _ (hmod (hWotsX a) hpos)
    unfold accepts2752 Uniform2752.ScreenedJudge.screenOK
    rw [decide_eq_true_eq, e]
    exact hs

#print axioms judge_ok_iff_2752
#print axioms judge_bad_iff_2752
#print axioms agrees2752_two
#print axioms agrees2752_three
#print axioms judge_ok_iff_screened_2752
end Uniform2752.JudgeAnswer23
