import Uniform2752OwnerRowPriced

/-! Statement and proofs; built by the lead before landing.

Widths 32 and 64 of `Uniform2752OwnerRowPriced.lean` (`owner_row2_fails_priced`, built clean at `.w16`): the same chain
for the PRICED trees `Uniform2754.Calls.shape .w32 = Uniform2754.Owner.shape5` and
`Uniform2754.Calls.shape .w64 = Uniform2754.Owner.shape6` (`Uniform2754CallsSearch.lean:15`, `Uniform2754Search.lean:37,54`).
Old statements restated: `owner_none_covered_screened_priced` and `owner_row2_fails_priced` (+ `_of_eq`, `_priced16`)
of `Uniform2752OwnerRowPriced.lean`. `trOfShp`, `shp_trOfShp` and `not_found_screened_k` are imported from there and not
restated.

New here, for each of the widths 32 and 64: `pricedTr32/64 := trOfShp (Calls.shape .w32/.w64)`, `shp_priced32/64`, `wf_priced32/64`
(`WFt`, by `Alias29.Shortage.Keys.Family.wf` and a kernel check, as `wf_priced`), `branch_priced32/64`
(`Replay.branch = true`, `decide +kernel`, as `branch_priced`), `owner_none_covered_screened_priced32/64`,
`owner_row2_fails_priced32/64`, `owner_row2_fails_priced_of_eq32/64`, and the link stated at the shape itself,
`owner_row2_fails_priced_w32` and `owner_row2_fails_priced_w64` (the `_priced16` analogues).
The root height `k` stays a parameter (it is not `limit 4`).

Constants: nothing becomes a function of the scan point `P` or of `K`. The tree data of the 2,754 line (list lengths
`722181, 9667, 2319, 1183, 162, 274, 17, 77, 211, 15, 5`, bit widths `7, 9, 9, 4, 8, 0, 0` and `7, 9, 9, 4, 4, 8, 0, 0`) stay
inside `Calls.shape`; `4`, `screenedRanks`, `failSpaceRaw 4` as in the `.w16` file. The shape facts (caps, spines) are in
`Uniform2752PricedShapeWide.lean` and are not needed here.

Named hypotheses: `miss` (the model's `evalWithAnswerFn .. (fullUP c (judgeAll 0 t) pricedTr32/64 k) = none`); the
`OwnerLink2` fields (`pres`, `short_iff`, `stops_cover`); `hω` (the row's sample is the model's sample on the priced tree).
None belongs to the acceptance interval (CandidateObligations items 1 and 15).
Not proved here: that the machine's `none` is the model's `none` on `pricedTr32/64`: the signer's contract (`MsUFSpec`)
searches `ftsShape 4`, not these trees.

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

/-- The search tree of the priced layer-0 shape at width 32. -/
def pricedTr32 : Tr := trOfShp (Uniform2754.Calls.shape .w32)

theorem shp_priced32 : shp pricedTr32 = Uniform2754.Calls.shape .w32 :=
  shp_trOfShp _

theorem wf_priced32 : WFt pricedTr32 :=
  Alias29.Shortage.Keys.Family.wf pricedTr32 (by decide +kernel)

theorem branch_priced32 : Replay.branch pricedTr32 = true := by
  decide +kernel

/-- The model's search on the priced tree returns `none` under the screened judge. -/
theorem owner_none_covered_screened_priced32 (h : Hash) (c : Ctx) (t k : ℕ)
    (miss : evalWithAnswerFn h (fullUP c (Uniform2752.JudgeAll.judgeAll 0 t) pricedTr32 k) = none) :
    failSpaceRaw 4 t screenedRanks (shp pricedTr32) (orcT h c pricedTr32 k 0) :=
  not_found_screened_k h c t (screenedLink t) pricedTr32 wf_priced32 branch_priced32 k miss

/-- The model returns `none` on the priced tree at the sample of `ω` (screened judge): the row fails at `ω`. -/
theorem owner_row2_fails_priced32 {Ω : Type} [Fintype Ω] (r0 : Uniform2752.FreshRetry.Row Ω 0) {t : ℕ}
    (L : OwnerLink2 r0 (shp pricedTr32) t screenedRanks)
    (h : Hash) (c : Ctx) (k : ℕ) (ω : Ω) (hω : L.g ω = orcT h c pricedTr32 k 0)
    (miss : evalWithAnswerFn h (fullUP c (Uniform2752.JudgeAll.judgeAll 0 t) pricedTr32 k) = none) :
    r0.fails ω := by
  have hf := owner_none_covered_screened_priced32 h c t k miss
  rw [← hω] at hf
  exact row2_covers r0 L ω hf

/-- The same for a link stated at any shape `a` equal to `shp pricedTr32`; the sample is compared by `HEq`. -/
theorem owner_row2_fails_priced_of_eq32 {Ω : Type} [Fintype Ω] (r0 : Uniform2752.FreshRetry.Row Ω 0)
    {a : Shp} (ea : shp pricedTr32 = a) {t : ℕ} (L : OwnerLink2 r0 a t screenedRanks)
    (h : Hash) (c : Ctx) (k : ℕ) (ω : Ω) (hω : HEq (L.g ω) (orcT h c pricedTr32 k 0))
    (miss : evalWithAnswerFn h (fullUP c (Uniform2752.JudgeAll.judgeAll 0 t) pricedTr32 k) = none) :
    r0.fails ω := by
  subst ea
  exact owner_row2_fails_priced32 r0 L h c k ω (eq_of_heq hω) miss

/-- The link stated at the priced shape `Uniform2754.Calls.shape .w32`. -/
theorem owner_row2_fails_priced_w32 {Ω : Type} [Fintype Ω] (r0 : Uniform2752.FreshRetry.Row Ω 0) {t : ℕ}
    (L : OwnerLink2 r0 (Uniform2754.Calls.shape .w32) t screenedRanks)
    (h : Hash) (c : Ctx) (k : ℕ) (ω : Ω) (hω : HEq (L.g ω) (orcT h c pricedTr32 k 0))
    (miss : evalWithAnswerFn h (fullUP c (Uniform2752.JudgeAll.judgeAll 0 t) pricedTr32 k) = none) :
    r0.fails ω :=
  owner_row2_fails_priced_of_eq32 r0 shp_priced32 L h c k ω hω miss

/-- The search tree of the priced layer-0 shape at width 64. -/
def pricedTr64 : Tr := trOfShp (Uniform2754.Calls.shape .w64)

theorem shp_priced64 : shp pricedTr64 = Uniform2754.Calls.shape .w64 :=
  shp_trOfShp _

theorem wf_priced64 : WFt pricedTr64 :=
  Alias29.Shortage.Keys.Family.wf pricedTr64 (by decide +kernel)

theorem branch_priced64 : Replay.branch pricedTr64 = true := by
  decide +kernel

/-- The model's search on the priced tree returns `none` under the screened judge. -/
theorem owner_none_covered_screened_priced64 (h : Hash) (c : Ctx) (t k : ℕ)
    (miss : evalWithAnswerFn h (fullUP c (Uniform2752.JudgeAll.judgeAll 0 t) pricedTr64 k) = none) :
    failSpaceRaw 4 t screenedRanks (shp pricedTr64) (orcT h c pricedTr64 k 0) :=
  not_found_screened_k h c t (screenedLink t) pricedTr64 wf_priced64 branch_priced64 k miss

/-- The model returns `none` on the priced tree at the sample of `ω` (screened judge): the row fails at `ω`. -/
theorem owner_row2_fails_priced64 {Ω : Type} [Fintype Ω] (r0 : Uniform2752.FreshRetry.Row Ω 0) {t : ℕ}
    (L : OwnerLink2 r0 (shp pricedTr64) t screenedRanks)
    (h : Hash) (c : Ctx) (k : ℕ) (ω : Ω) (hω : L.g ω = orcT h c pricedTr64 k 0)
    (miss : evalWithAnswerFn h (fullUP c (Uniform2752.JudgeAll.judgeAll 0 t) pricedTr64 k) = none) :
    r0.fails ω := by
  have hf := owner_none_covered_screened_priced64 h c t k miss
  rw [← hω] at hf
  exact row2_covers r0 L ω hf

/-- The same for a link stated at any shape `a` equal to `shp pricedTr64`; the sample is compared by `HEq`. -/
theorem owner_row2_fails_priced_of_eq64 {Ω : Type} [Fintype Ω] (r0 : Uniform2752.FreshRetry.Row Ω 0)
    {a : Shp} (ea : shp pricedTr64 = a) {t : ℕ} (L : OwnerLink2 r0 a t screenedRanks)
    (h : Hash) (c : Ctx) (k : ℕ) (ω : Ω) (hω : HEq (L.g ω) (orcT h c pricedTr64 k 0))
    (miss : evalWithAnswerFn h (fullUP c (Uniform2752.JudgeAll.judgeAll 0 t) pricedTr64 k) = none) :
    r0.fails ω := by
  subst ea
  exact owner_row2_fails_priced64 r0 L h c k ω (eq_of_heq hω) miss

/-- The link stated at the priced shape `Uniform2754.Calls.shape .w64`. -/
theorem owner_row2_fails_priced_w64 {Ω : Type} [Fintype Ω] (r0 : Uniform2752.FreshRetry.Row Ω 0) {t : ℕ}
    (L : OwnerLink2 r0 (Uniform2754.Calls.shape .w64) t screenedRanks)
    (h : Hash) (c : Ctx) (k : ℕ) (ω : Ω) (hω : HEq (L.g ω) (orcT h c pricedTr64 k 0))
    (miss : evalWithAnswerFn h (fullUP c (Uniform2752.JudgeAll.judgeAll 0 t) pricedTr64 k) = none) :
    r0.fails ω :=
  owner_row2_fails_priced_of_eq64 r0 shp_priced64 L h c k ω hω miss

#print axioms shp_priced32
#print axioms shp_priced64
#print axioms wf_priced32
#print axioms wf_priced64
#print axioms branch_priced32
#print axioms branch_priced64
#print axioms owner_none_covered_screened_priced32
#print axioms owner_none_covered_screened_priced64
#print axioms owner_row2_fails_priced32
#print axioms owner_row2_fails_priced64
#print axioms owner_row2_fails_priced_of_eq32
#print axioms owner_row2_fails_priced_of_eq64
#print axioms owner_row2_fails_priced_w32
#print axioms owner_row2_fails_priced_w64
end
end Alias29.Shortage.Keys.Family
