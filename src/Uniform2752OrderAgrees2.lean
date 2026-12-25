import Uniform2752OrderAgrees
import Uniform2752SignerTables

/-! Statement and proofs; built by the lead before landing.

The signer's unranking defined from the census-row tables of `Uniform2752.SignerTables`
instead of the old `Alias29.Images.Dp.htV` / `htW` (those are wrong at layers 2 and 3).

`unrankWots2752 l r` has the shape of `Alias29.Images.FieldTree.Sr.unrankWots`, with
sum `Uniform2752.SignerTables.htV l` (435, 396, 434, 397), constant digit width `width2752 l`
(54 at even layers, 43 at odd ones: the width of every digit except the first digit of layer 3,
which is 42) and `21 + l % 2` digits split into halves `(n+1)/2` and `n/2`.

Proved here, with no hypothesis:
* `orderAgrees2752_zero`, `orderAgrees2752_one`, `orderAgrees2752_two`: at layers 0, 1, 2 the
  decoder agrees with `Uniform2752.CountScreen.unrank (layer l)` below `words.card`, by the
  method of `Uniform2752.OrderAgrees.orderAgrees_of` (constant width, `hU` by unfolding).
* `unrankWots2752_eq_old`: for `l < 2` it is the old `unrankWots l`, hence
  `orderAgrees2752_iff_old`: `OrderAgrees2752 l` is the old `OrderAgrees l` for `l < 2`.

Layer 3 is not covered here: its first digit has width 42, so it is not a constant-width layer. -/

set_option autoImplicit false

namespace Uniform2752.OrderAgrees2

open Alias29.Images.Dp (cntW)
open Alias29.Images.FieldTree.Sr (splitFind unrankHalf)
open Uniform2752.OrderAgrees (listOf getD_ofFn decode_const)

/-- Digit width of the signer's decoder: 54 at even layers, 43 at odd ones. -/
def width2752 (l : ℕ) : ℕ := if l % 2 = 0 then 54 else 43

/-- Number of digits: 21 at even layers, 22 at odd ones. -/
def len2752 (l : ℕ) : ℕ := 21 + l % 2

/-- The signer's unranking with the tables of `Uniform2752.SignerTables`. -/
def unrankWots2752 (l r : ℕ) : List ℕ :=
  let x := splitFind (width2752 l) ((len2752 l + 1) / 2) (len2752 l / 2)
    (Uniform2752.SignerTables.htV l) (Uniform2752.SignerTables.htV l) 0 r
  let R := cntW (width2752 l) (len2752 l / 2) (Uniform2752.SignerTables.htV l - x.1)
  unrankHalf (width2752 l) ((len2752 l + 1) / 2) x.1 (x.2 / R) ++
    unrankHalf (width2752 l) (len2752 l / 2) (Uniform2752.SignerTables.htV l - x.1) (x.2 % R)

/-- Agreement of `unrankWots2752` with the proved unranking of the census row. -/
def OrderAgrees2752 (l : ℕ) : Prop :=
  ∀ r < (Uniform2752.CountScreen.layer l).words.card,
    Uniform2752.ScreenedJudge.wordOf l (unrankWots2752 l r) =
      Uniform2752.CountScreen.unrank (Uniform2752.CountScreen.layer l) r

/-- The decoder is `listOf` at width `width2752 l`, `len2752 l` digits and sum `htV l`. -/
theorem unrankWots2752_eq_listOf (l r : ℕ) :
    unrankWots2752 l r =
      listOf (width2752 l) (len2752 l) (Uniform2752.SignerTables.htV l) r := rfl

/-- The same method as `Uniform2752.OrderAgrees.orderAgrees_of`, for `unrankWots2752`. -/
theorem orderAgrees2752_of {l w : ℕ}
    (hw : ∀ i, (Uniform2752.CountScreen.layer l).widths i = w)
    (hU : ∀ r, unrankWots2752 l r =
      listOf w ((Uniform2752.CountScreen.layer l).plain + 9) (Uniform2752.CountScreen.newV l) r) :
    OrderAgrees2752 l := by
  intro r hr
  have hc : (Uniform2752.CountScreen.layer l).widths =
      fun _ : Fin ((Uniform2752.CountScreen.layer l).plain + 9) => w := funext hw
  have hr0 : r < (Uniform2752.Rank.words (Uniform2752.CountScreen.layer l).widths
      (Uniform2752.CountScreen.newV l)).card := hr
  rw [hc] at hr0
  have hdec : Uniform2752.CountScreen.unrank (Uniform2752.CountScreen.layer l) r =
      Uniform2752.Rank.decode
        (fun _ : Fin ((Uniform2752.CountScreen.layer l).plain + 9) => w)
        (Uniform2752.CountScreen.newV l) r := by
    show Uniform2752.Rank.decode (Uniform2752.CountScreen.layer l).widths
      (Uniform2752.CountScreen.newV l) r = _
    rw [hc]
  have hE := decode_const w ((Uniform2752.CountScreen.layer l).plain + 9)
    (Uniform2752.CountScreen.newV l) r hr0
  funext i
  show (unrankWots2752 l r).getD i.val 0 = Uniform2752.CountScreen.unrank
    (Uniform2752.CountScreen.layer l) r i
  rw [hU r, hdec, ← hE, getD_ofFn]

/-- Layers 0, 1, 2 have constant digit width `width2752 l`. -/
theorem widths_const {l : ℕ} (hl : l < 3) (i : Fin ((Uniform2752.CountScreen.layer l).plain + 9)) :
    (Uniform2752.CountScreen.layer l).widths i = width2752 l := by
  rw [(Uniform2752.CountScreen.geometry).2.2 l (by omega) i]
  have h3 : l ≠ 3 := by omega
  unfold width2752
  simp [h3]

/-- The digit count of the row is `len2752 l`. -/
theorem plain_nine {l : ℕ} (hl : l < 4) :
    (Uniform2752.CountScreen.layer l).plain + 9 = len2752 l :=
  (Uniform2752.CountScreen.geometry).2.1 l hl

theorem orderAgrees2752_lt {l : ℕ} (hl : l < 3) : OrderAgrees2752 l := by
  refine orderAgrees2752_of (w := width2752 l) (fun i => widths_const hl i) ?_
  intro r
  rw [plain_nine (by omega), ← Uniform2752.SignerTables.htV_eq_newV (by omega)]
  rfl

/-- Layer 0: sum 435, width 54. -/
theorem orderAgrees2752_zero : OrderAgrees2752 0 := orderAgrees2752_lt (by decide)

/-- Layer 1: sum 396, width 43. -/
theorem orderAgrees2752_one : OrderAgrees2752 1 := orderAgrees2752_lt (by decide)

/-- Layer 2: sum 434, 21 digits of width 54. -/
theorem orderAgrees2752_two : OrderAgrees2752 2 := orderAgrees2752_lt (by decide)

/-- For `l < 2` the new decoder is the old one. -/
theorem unrankWots2752_eq_old {l : ℕ} (hl : l < 2) :
    unrankWots2752 l = Alias29.Images.FieldTree.Sr.unrankWots l := by
  funext r
  interval_cases l <;> rfl

/-- At layers 0, 1 the new statement is the old one. -/
theorem orderAgrees2752_iff_old {l : ℕ} (hl : l < 2) :
    OrderAgrees2752 l ↔ Uniform2752.ScreenedJudge.OrderAgrees l := by
  unfold OrderAgrees2752 Uniform2752.ScreenedJudge.OrderAgrees
  rw [unrankWots2752_eq_old hl]

#print axioms orderAgrees2752_of
#print axioms orderAgrees2752_zero
#print axioms orderAgrees2752_one
#print axioms orderAgrees2752_two
#print axioms unrankWots2752_eq_old
#print axioms orderAgrees2752_iff_old
end Uniform2752.OrderAgrees2
