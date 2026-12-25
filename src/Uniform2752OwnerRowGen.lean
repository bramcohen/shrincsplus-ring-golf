import Uniform2752OwnerRow2

/-! Statement and proofs; built by the lead before landing.

Tree-generic restatement of `Uniform2752OwnerRow2.lean` (namespace `Alias29.Shortage.Keys.Family`, the same as there).
`OwnerLink2` is already stated for an arbitrary `a : Shp`; the only place `tr 4` entered is the premise `ea : a = tr 4`
of `ownerRow2_short_le` (line 65), `ownerRow2_fails_le` (line 79) and `first_of_link2` (line 106), used only through
`goodn_fits_of_eq ea` (`Uniform2752OwnerRow.lean:102`). It is replaced by the named hypothesis

* `hfit : pr (fun o : Orc Alias29.Shortage.Node Alias29.Shortage.Ans a => ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a o)
    ≤ ((Uniform2752.Bridge.loss 0 : ℚ) : ℝ)`

exactly the conclusion of `goodn_fits_of_eq` with `a` in place of `tr 4`.

Restated: `ownerRow2_short_le_gen`, `ownerRow2_fails_le_gen`, `first_of_link2_gen` (each with `hfit`), and the old statements
for `a = tr 4` as the corollaries `ownerRow2_short_le_tr4`, `ownerRow2_fails_le_tr4`, `first_of_link2_tr4`
(proved by `..._gen ... (goodn_fits_of_eq ea)`). `row2_covers` does not mention `tr 4` and `owner_row2_fails` is stated at
`shp (ftsShape 4)` without `ea`; both are already as general as the data allows and are used from
`Uniform2752OwnerRow2` unchanged (no restatement).

Constants: nothing becomes a function of P. `Uniform2752.Bridge.loss 0`, `14`, `722181` stay as in the old file.

Hypotheses: `hfit` (the `Goodn` failure bound for the tree `a`). The `OwnerLink2` fields are unchanged.

Joint satisfiability: `hfit` holds for `a = tr 4` by `goodn_fits_of_eq`; for the priced tree
`Uniform2754.Calls.shape .w16` it is the output of the PricedCount module, not yet established. -/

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

theorem ownerRow2_short_le_gen {Ω : Type} [Fintype Ω] (r0 : Uniform2752.FreshRetry.Row Ω 0) {a : Shp}
    (hfit : pr (fun o : Orc Alias29.Shortage.Node Alias29.Shortage.Ans a =>
      ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a o) ≤ ((Uniform2752.Bridge.loss 0 : ℚ) : ℝ))
    {t : ℕ} {s : Finset ℕ} (L : OwnerLink2 r0 a t s) :
    pr r0.short ≤ ((Uniform2753.CountScreen.Rates.loss 0 : ℚ) : ℝ) := by
  have e1 : r0.short = fun ω : Ω =>
      ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a (L.g ω).1 :=
    funext fun ω => propext (L.short_iff ω)
  have e : Uniform2753.CountScreen.Rates.loss 0 = Uniform2752.Bridge.loss 0 := rfl
  rw [e1, e]
  exact L.pres.trans hfit

theorem ownerRow2_fails_le_gen {Ω : Type} [Fintype Ω] (r0 : Uniform2752.FreshRetry.Row Ω 0) {a : Shp}
    (hfit : pr (fun o : Orc Alias29.Shortage.Node Alias29.Shortage.Ans a =>
      ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a o) ≤ ((Uniform2752.Bridge.loss 0 : ℚ) : ℝ))
    {t : ℕ} {s : Finset ℕ} (L : OwnerLink2 r0 a t s) :
    pr r0.fails ≤ ((Uniform2752.CarryPath.share 0 : ℚ) : ℝ) :=
  Uniform2752.FreshRetry.Row.le r0 (by decide) (ownerRow2_short_le_gen r0 hfit L)

theorem first_of_link2_gen {Ω : Type} [Fintype Ω]
    (row : (i : Fin 4) → Uniform2752.FreshRetry.Row Ω i.val)
    {a : Shp}
    (hfit : pr (fun o : Orc Alias29.Shortage.Node Alias29.Shortage.Ans a =>
      ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a o) ≤ ((Uniform2752.Bridge.loss 0 : ℚ) : ℝ))
    {t : ℕ} {s : Finset ℕ} (L : OwnerLink2 (row 0) a t s) :
    pr (row 0).short ≤ ((Uniform2753.CountScreen.Rates.loss 0 : ℚ) : ℝ) :=
  ownerRow2_short_le_gen (row 0) hfit L

/-- The old statement for `a = tr 4`. -/
theorem ownerRow2_short_le_tr4 {Ω : Type} [Fintype Ω] (r0 : Uniform2752.FreshRetry.Row Ω 0) {a : Shp}
    (ea : a = Alias29.Shortage.tr 4) {t : ℕ} {s : Finset ℕ} (L : OwnerLink2 r0 a t s) :
    pr r0.short ≤ ((Uniform2753.CountScreen.Rates.loss 0 : ℚ) : ℝ) :=
  ownerRow2_short_le_gen r0 (goodn_fits_of_eq ea) L

theorem ownerRow2_fails_le_tr4 {Ω : Type} [Fintype Ω] (r0 : Uniform2752.FreshRetry.Row Ω 0) {a : Shp}
    (ea : a = Alias29.Shortage.tr 4) {t : ℕ} {s : Finset ℕ} (L : OwnerLink2 r0 a t s) :
    pr r0.fails ≤ ((Uniform2752.CarryPath.share 0 : ℚ) : ℝ) :=
  ownerRow2_fails_le_gen r0 (goodn_fits_of_eq ea) L

theorem first_of_link2_tr4 {Ω : Type} [Fintype Ω]
    (row : (i : Fin 4) → Uniform2752.FreshRetry.Row Ω i.val)
    {a : Shp} (ea : a = Alias29.Shortage.tr 4) {t : ℕ} {s : Finset ℕ} (L : OwnerLink2 (row 0) a t s) :
    pr (row 0).short ≤ ((Uniform2753.CountScreen.Rates.loss 0 : ℚ) : ℝ) :=
  first_of_link2_gen row (goodn_fits_of_eq ea) L

#print axioms ownerRow2_short_le_gen
#print axioms ownerRow2_fails_le_gen
#print axioms first_of_link2_gen
#print axioms ownerRow2_short_le_tr4
#print axioms ownerRow2_fails_le_tr4
#print axioms first_of_link2_tr4
end
end Alias29.Shortage.Keys.Family
