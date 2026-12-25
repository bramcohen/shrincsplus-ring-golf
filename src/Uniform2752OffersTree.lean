import Uniform2752Loop2752
import Alias29ColumnFamilyShapes

/-! Statement and proofs; built by the lead before landing.

The signer's tree for a hypertree layer is `Alias29.Shortage.Keys.Family.model i` (`htShape i` for
`i < 3`). Its root is a `Tr.join` whose list length is `mTop i`, so `OffersCount (i + 1) (model i)`
holds exactly when `mTop i = (data (i + 1)).offers`.

* `model_offers` (the lemma): that equality as the hypothesis.
* The equality holds for `i = 0` (`898520`) and `i = 2` (`1328199`): `htShape_zero`, `htShape_two`.
* It fails for `i = 1`: `mTop 1 = 1064219` while `(data 2).offers = 1090041`
  (`mTop_one_ne`). Alias29SrContext.lean:13 still has the old width.
* The table tree `ftsShape (k + 1)` has root width `mTop 4 = 722181 = (data 0).offers`
  (`fts_offers`). -/

set_option autoImplicit false

namespace Uniform2752.OffersTree

open Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr

/-- The root of `shape t nd (m + 1) 0 0` is a join with list length `mTop t`, for `m ≠ 0`. -/
theorem shape_root_join (t nd m : ℕ) (hm : m ≠ 0 ∨ 0 < nd) :
    ∃ (b : ℕ) (tl tr' : Tr), shape t nd (m + 1) 0 0 = Tr.join b (mTop t) tl tr' := by
  have h : ¬ (m = 0 ∧ nd ≤ 2 * 0) := fun h => by rcases hm with hm | hm <;> omega
  rw [shape, if_neg h, if_pos rfl]
  exact ⟨_, _, _, rfl⟩

/-- Abstract form: a shape with root width equal to `(data L).offers` has `OffersCount L`. -/
theorem shape_offers (t nd m L : ℕ) (hm : m ≠ 0 ∨ 0 < nd)
    (hw : mTop t = (Uniform2752.CountScreen.data L).offers) :
    Uniform2752.Loop2752.OffersCount L (shape t nd (m + 1) 0 0) := by
  rcases shape_root_join t nd m hm with ⟨b, tl, tr', e⟩
  exact ⟨b, tl, tr', by rw [e, hw]⟩

/-- The height of a lower tree is at least two, so its root is a join. -/
theorem htHeight_succ (l : ℕ) :
    ∃ m : ℕ, m ≠ 0 ∧ Alias29.Images.Tree.htHeight l - 1 = m + 1 := by
  refine ⟨Alias29.Images.Tree.htHeight l - 2, ?_, ?_⟩ <;>
    unfold Alias29.Images.Tree.htHeight <;> split_ifs <;> omega

theorem htShape_offers (l L : ℕ) (hw : mTop l = (Uniform2752.CountScreen.data L).offers) :
    Uniform2752.Loop2752.OffersCount L (htShape l) := by
  rcases htHeight_succ l with ⟨m, hm, e⟩
  unfold htShape
  rw [e]
  exact shape_offers l (Alias29.Images.Tree.htDeep l / 2) m L (Or.inl hm) hw

/-- THE LEMMA. The signer's tree `model i` (`i < 3`) is `Tr.join b (data (i + 1)).offers tl tr'`
provided its root width `mTop i` equals `(data (i + 1)).offers`. -/
theorem model_offers (i : ℕ) (hi : i < 3)
    (hw : mTop i = (Uniform2752.CountScreen.data (i + 1)).offers) :
    Uniform2752.Loop2752.OffersCount (i + 1) (Alias29.Shortage.Keys.Family.model i) := by
  unfold Alias29.Shortage.Keys.Family.model
  rw [if_pos hi]
  exact htShape_offers i (i + 1) hw

theorem htShape_zero : Uniform2752.Loop2752.OffersCount 1 (htShape 0) :=
  htShape_offers 0 1 rfl

theorem htShape_two : Uniform2752.Loop2752.OffersCount 3 (htShape 2) :=
  htShape_offers 2 3 rfl

/-- The obstacle: the width of the middle tree on main is not the 2,752 count. -/
theorem mTop_one_ne : mTop 1 ≠ (Uniform2752.CountScreen.data 2).offers := by
  decide

/-- The table tree (layer 0) has the right root width. -/
theorem fts_offers (k : ℕ) :
    Uniform2752.Loop2752.OffersCount 0 (ftsShape (k + 1)) := by
  unfold ftsShape
  exact shape_offers 4 (2 ^ (k + 1)) k 0 (Or.inr (by positivity)) rfl

#print axioms model_offers
#print axioms htShape_zero
#print axioms htShape_two
#print axioms mTop_one_ne
end Uniform2752.OffersTree
