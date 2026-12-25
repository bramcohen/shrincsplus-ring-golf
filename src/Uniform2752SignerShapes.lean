import Uniform2752OffersTree
import Uniform2752JoinTails

/-! Statement and proofs; built by the lead before landing.

The signer's trees with the 2,752 root widths. `mTop` on main (2,754 users) is untouched; here
`mTop2752 = [898520, 1090041, 1328199, 1, 722181]` replaces it in copies of `shape`, `htShape`,
`ftsShape`.

* `OffersCount` holds with no hypothesis at all four layers: `ftsShape2752 (k + 1)` for layer 0
  (`fts2752_offers`), `htShape2752 0, 1, 2` for layers 1, 2, 3 (`htShape2752_zero/one/two`).
* The root width table agrees with `Uniform2752.JoinTails.widths i` at index 0 (`mTop2752_eq_widths`).
* The child widths do not: `mCap i d` (from `Alias29.Cycles.profiles`) is different from
  `(widths i).get d` for every `i < 3` and every index `d = 1..8` (`mCap_ne_widths`, and the
  explicit lemmas `mCap_ne_widths_zero_one` etc.). No equality holds. -/

set_option autoImplicit false

namespace Uniform2752.SignerShapes

open Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr

/-- The 2,752 top-width table (layer 0 table tree is entry 4). -/
def mTop2752 (l : ℕ) : ℕ := [898520, 1090041, 1328199, 1, 722181].getD l 1

/-- `Alias29.Images.FieldTree.Sr.shape` with `mTop2752` in place of `mTop`. -/
def shape2752 (t nd : ℕ) : ℕ → ℕ → ℕ → Tr
  | 0, _, _ => .tip (mNonce t)
  | m + 1, d, i =>
    if m = 0 ∧ nd ≤ 2 * i then .tip (mNonce t)
    else .join (if m = 0 ∨ m = 1 ∧ nd ≤ 4 * i then mBitTip t else mBit t (d + 1))
      (if d = 0 then mTop2752 t else mCap t d)
      (shape2752 t nd m (d + 1) (2 * i)) (shape2752 t nd m (d + 1) (2 * i + 1))

/-- `htShape` with `mTop2752`. -/
def htShape2752 (l : ℕ) : Tr :=
  shape2752 l (Alias29.Images.Tree.htDeep l / 2) (Alias29.Images.Tree.htHeight l - 1) 0 0

/-- `ftsShape` with `mTop2752`. -/
def ftsShape2752 (uLog : ℕ) : Tr := shape2752 4 (2 ^ uLog) uLog 0 0

/-- The root of `shape2752 t nd (m + 1) 0 0` is a join with list length `mTop2752 t`. -/
theorem shape2752_root_join (t nd m : ℕ) (hm : m ≠ 0 ∨ 0 < nd) :
    ∃ (b : ℕ) (tl tr' : Tr), shape2752 t nd (m + 1) 0 0 = Tr.join b (mTop2752 t) tl tr' := by
  have h : ¬ (m = 0 ∧ nd ≤ 2 * 0) := fun h => by rcases hm with hm | hm <;> omega
  rw [shape2752, if_neg h, if_pos rfl]
  exact ⟨_, _, _, rfl⟩

/-- Abstract form. -/
theorem shape2752_offers (t nd m L : ℕ) (hm : m ≠ 0 ∨ 0 < nd)
    (hw : mTop2752 t = (Uniform2752.CountScreen.data L).offers) :
    Uniform2752.Loop2752.OffersCount L (shape2752 t nd (m + 1) 0 0) := by
  rcases shape2752_root_join t nd m hm with ⟨b, tl, tr', e⟩
  exact ⟨b, tl, tr', by rw [e, hw]⟩

theorem htShape2752_offers (l L : ℕ) (hw : mTop2752 l = (Uniform2752.CountScreen.data L).offers) :
    Uniform2752.Loop2752.OffersCount L (htShape2752 l) := by
  rcases Uniform2752.OffersTree.htHeight_succ l with ⟨m, hm, e⟩
  unfold htShape2752
  rw [e]
  exact shape2752_offers l (Alias29.Images.Tree.htDeep l / 2) m L (Or.inl hm) hw

/-- Layer 1. -/
theorem htShape2752_zero : Uniform2752.Loop2752.OffersCount 1 (htShape2752 0) :=
  htShape2752_offers 0 1 rfl

/-- Layer 2 (the case that fails with `mTop`). -/
theorem htShape2752_one : Uniform2752.Loop2752.OffersCount 2 (htShape2752 1) :=
  htShape2752_offers 1 2 rfl

/-- Layer 3. -/
theorem htShape2752_two : Uniform2752.Loop2752.OffersCount 3 (htShape2752 2) :=
  htShape2752_offers 2 3 rfl

/-- Layer 0, the table tree. -/
theorem fts2752_offers (k : ℕ) :
    Uniform2752.Loop2752.OffersCount 0 (ftsShape2752 (k + 1)) := by
  unfold ftsShape2752
  exact shape2752_offers 4 (2 ^ (k + 1)) k 0 (Or.inr (by positivity)) rfl

/-! ### Child widths against `JoinTails.widths` -/

/-- The root widths agree with the certificate table. -/
theorem mTop2752_eq_widths (i : Fin 3) :
    mTop2752 i.val = (Uniform2752.JoinTails.widths i).get 0 := by
  fin_cases i <;> rfl

/-- Child width `mCap i d` is different from `JoinTails.widths i` at every index `1..8`. -/
theorem mCap_ne_widths :
    ∀ (i : Fin 3) (d : Fin 8),
      mCap i.val (d.val + 1) ≠ (Uniform2752.JoinTails.widths i).get d.succ := by
  decide +kernel

theorem mCap_ne_widths_zero_one :
    ¬ (mCap 0 1 = (Uniform2752.JoinTails.widths 0).get 1) := by decide +kernel

theorem mCap_ne_widths_one_one :
    ¬ (mCap 1 1 = (Uniform2752.JoinTails.widths 1).get 1) := by decide +kernel

theorem mCap_ne_widths_two_one :
    ¬ (mCap 2 1 = (Uniform2752.JoinTails.widths 2).get 1) := by decide +kernel

/-- Last index: `mCap` falls back to its default `1` for layers 0 and 2. -/
theorem mCap_ne_widths_zero_eight :
    ¬ (mCap 0 8 = (Uniform2752.JoinTails.widths 0).get 8) := by decide +kernel

theorem mCap_ne_widths_one_eight :
    ¬ (mCap 1 8 = (Uniform2752.JoinTails.widths 1).get 8) := by decide +kernel

theorem mCap_ne_widths_two_eight :
    ¬ (mCap 2 8 = (Uniform2752.JoinTails.widths 2).get 8) := by decide +kernel

#print axioms htShape2752_zero
#print axioms htShape2752_one
#print axioms htShape2752_two
#print axioms fts2752_offers
#print axioms mTop2752_eq_widths
#print axioms mCap_ne_widths
end Uniform2752.SignerShapes
