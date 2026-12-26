import Uniform2752OwnerRow2
import Uniform2752ScreenedLink0
import Uniform2754CallsSearch

/-! Statement and proofs; built by the lead before landing.

Analogue of `owner_row2_fails` (`Uniform2752OwnerRow2.lean:89`) for the PRICED tree
`P16 := Uniform2754.Calls.shape .w16 = Uniform2754.Owner.shape4`
(`Uniform2754CallsSearch.lean:14`, `Uniform2754Search.lean:21`).

**What `ownerShape 4` is.** `Uniform2754.Owner.ownerShape 4` (`Uniform2754Owner.lean:139`) is a `Shp` (not a `Tr`): the bottom
subtree `join 0 616 h h` with `h = join 0 25 (tip 5) (tip 5)` of `P16`, the layer-0 owner. It is NOT `shp (ftsShape 4)`
and not `model 4`: `shp (ftsShape 4) = Alias29.Shortage.tr 4` (`treeFacts`, `fts_is_tr`) has left spine
`(6,722181),(9,6839),(9,1965),(7,1096),(0,422)`, whereas `P16` has `(7,722181),(9,9667),(9,2319),(8,1183),(0,616),(0,25),(0,5)`;
they differ (`Uniform2752OwnerTreeFacts.tr_ne_priced`) and share only the root list length 722181. So the priced
statement is NOT a corollary of `owner_row2_fails`; `owner_none_covered_screened` cannot be reused because its tree facts
(`treeFacts`) are those of `model 4`.

**What is new.**
* `trOfShp : Shp → Tr`, the inverse of `shp` (`shp_trOfShp`); `pricedTr := trOfShp P16`, so `shp pricedTr = P16` (`shp_priced`).
* The two tree facts the generic search lemma needs, for `pricedTr`, by kernel evaluation of closed terms:
  `wf_priced : WFt pricedTr` (via `readyTree`, as `treeFacts` does) and `branch_priced : Replay.branch pricedTr = true`.
* `not_found_screened_k`: `not_found_screened` (`Uniform2752OwnerRow.lean:131`) with the height `k` of the root a variable
  instead of `limit 4`. The proof is the old one; `SearchP.unfailed` already takes `{k}`. `limit 4 = 4` is the height of
  `ftsShape 4`; `P16` has six joins on its left spine, so its root height is 6, hence `k` is a parameter.
* `owner_none_covered_screened_priced`: the model's search on `pricedTr` returning `none` under the screened judge gives
  `failSpaceRaw 4 t screenedRanks (shp pricedTr) (orcT h c pricedTr k 0)`.
* `owner_row2_fails_priced`: with `L : OwnerLink2 r0 (shp pricedTr) t screenedRanks`, the row fails at `ω` when `L.g ω` is that
  sample. `owner_row2_fails_priced_of_eq` / `owner_row2_fails_priced16` state it for `a = P16` through an equation
  `shp pricedTr = a` and `HEq` on the sample (no cast needed). `row2_covers` is already generic in `a` and is used unchanged.

Constants: nothing becomes a function of the scan point `P`. The tree data of the 2,754 line (`722181, 9667, 2319, 1183, 616,
25, 5`, bits `7, 9, 9, 8, 0, 0`) stay inside `Calls.shape .w16`; `14`, `screenedRanks`, `failSpaceRaw 4` as in the old file.

Named hypotheses: `miss` (the model's `evalWithAnswerFn .. (fullUP c (judgeAll 0 t) pricedTr k) = none`, a hypothesis on the
model run, as in `owner_row2_fails`); the `OwnerLink2` fields (`pres`, `short_iff`, `stops_cover`) as in `Uniform2752OwnerRow2`;
`hω` (the row's sample is the model's sample on `pricedTr`). None belongs to the acceptance interval (items 1 and 15).
Not proved here: that the machine's `none` is the model's `none` on `pricedTr`: the signer's contract (`MsUFSpec`) searches
`ftsShape 4`, not `pricedTr`; this is an input of the priced-wire statement, not of this file.

Joint satisfiability: `miss` and `hω` constrain only the free `h : Hash`, `c : Ctx`, `ω`, and `OwnerLink2` is satisfiable by
the transport `g` with `short := fun ω => ¬ Goodn (g ω).1` (`short_iff` is `Iff.rfl`), as in `Uniform2752OwnerRow2`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External.Experiment Alias29.SearchCost
open Alias29.Images
noncomputable section
open OracleComp OracleSpec FieldTree FieldTree.Sr FieldTree.Sr.Signer
open scoped Classical

/-- The search tree with the same joins as a shape. -/
def trOfShp : Shp → Tr
  | .tip r => .tip r
  | .join b n l r => .join b n (trOfShp l) (trOfShp r)

theorem shp_trOfShp : ∀ s : Shp, shp (trOfShp s) = s
  | .tip r => rfl
  | .join b n l r => by
    simp only [trOfShp, shp, shp_trOfShp l, shp_trOfShp r]

/-- The search tree of the priced layer-0 shape. -/
def pricedTr : Tr := trOfShp (Uniform2754.Calls.shape .w16)

theorem shp_priced : shp pricedTr = Uniform2754.Calls.shape .w16 :=
  shp_trOfShp _

theorem wf_priced : WFt pricedTr :=
  Alias29.Shortage.Keys.Family.wf pricedTr (by decide +kernel)

theorem branch_priced : Replay.branch pricedTr = true := by
  decide +kernel

/-- `not_found_screened` with the root height `k` free. -/
theorem not_found_screened_k (h : Hash) (c : Ctx) (t : ℕ) (L : ScreenedLink t)
    (tt : Tr) (wf : WFt tt) (br : Replay.branch tt = true) (k : ℕ)
    (miss : evalWithAnswerFn h (fullUP c (Uniform2752.JudgeAll.judgeAll 0 t) tt k) = none) :
    failSpaceRaw 4 t screenedRanks (shp tt) (orcT h c tt k 0) := by
  cases tt with
  | tip => contradiction
  | join b n l r =>
    unfold failSpaceRaw
    by_contra! no
    exact SearchP.unfailed h c (Uniform2752.JudgeAll.judgeAll 0 t) _ _ L.ok_iff L.refused_iff
      wf no.1 (by simpa using no.2) miss

/-- The model's search on the priced tree returns `none` under the screened judge: the shortage of the lazy phase
happens or every offered root input is refused. -/
theorem owner_none_covered_screened_priced (h : Hash) (c : Ctx) (t k : ℕ)
    (miss : evalWithAnswerFn h (fullUP c (Uniform2752.JudgeAll.judgeAll 0 t) pricedTr k) = none) :
    failSpaceRaw 4 t screenedRanks (shp pricedTr) (orcT h c pricedTr k 0) :=
  not_found_screened_k h c t (screenedLink t) pricedTr wf_priced branch_priced k miss

/-- The model returns `none` on the priced tree at the sample of `ω` (screened judge): the row fails at `ω`. -/
theorem owner_row2_fails_priced {Ω : Type} [Fintype Ω] (r0 : Uniform2752.FreshRetry.Row Ω 0) {t : ℕ}
    (L : OwnerLink2 r0 (shp pricedTr) t screenedRanks)
    (h : Hash) (c : Ctx) (k : ℕ) (ω : Ω) (hω : L.g ω = orcT h c pricedTr k 0)
    (miss : evalWithAnswerFn h (fullUP c (Uniform2752.JudgeAll.judgeAll 0 t) pricedTr k) = none) :
    r0.fails ω := by
  have hf := owner_none_covered_screened_priced h c t k miss
  rw [← hω] at hf
  exact row2_covers r0 L ω hf

/-- The same for a link stated at any shape `a` equal to `shp pricedTr`; the sample is compared by `HEq`. -/
theorem owner_row2_fails_priced_of_eq {Ω : Type} [Fintype Ω] (r0 : Uniform2752.FreshRetry.Row Ω 0)
    {a : Shp} (ea : shp pricedTr = a) {t : ℕ} (L : OwnerLink2 r0 a t screenedRanks)
    (h : Hash) (c : Ctx) (k : ℕ) (ω : Ω) (hω : HEq (L.g ω) (orcT h c pricedTr k 0))
    (miss : evalWithAnswerFn h (fullUP c (Uniform2752.JudgeAll.judgeAll 0 t) pricedTr k) = none) :
    r0.fails ω := by
  subst ea
  exact owner_row2_fails_priced r0 L h c k ω (eq_of_heq hω) miss

/-- The link stated at the priced shape `Uniform2754.Calls.shape .w16`. -/
theorem owner_row2_fails_priced16 {Ω : Type} [Fintype Ω] (r0 : Uniform2752.FreshRetry.Row Ω 0) {t : ℕ}
    (L : OwnerLink2 r0 (Uniform2754.Calls.shape .w16) t screenedRanks)
    (h : Hash) (c : Ctx) (k : ℕ) (ω : Ω) (hω : HEq (L.g ω) (orcT h c pricedTr k 0))
    (miss : evalWithAnswerFn h (fullUP c (Uniform2752.JudgeAll.judgeAll 0 t) pricedTr k) = none) :
    r0.fails ω :=
  owner_row2_fails_priced_of_eq r0 shp_priced L h c k ω hω miss

#print axioms shp_trOfShp
#print axioms shp_priced
#print axioms wf_priced
#print axioms branch_priced
#print axioms not_found_screened_k
#print axioms owner_none_covered_screened_priced
#print axioms owner_row2_fails_priced
#print axioms owner_row2_fails_priced_of_eq
#print axioms owner_row2_fails_priced16
end
end Alias29.Shortage.Keys.Family
