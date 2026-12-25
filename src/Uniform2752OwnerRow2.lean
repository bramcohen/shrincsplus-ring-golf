import Uniform2752OwnerRow
import Uniform2752ScreenedLink0

/-! Statement and proofs; built by the lead before landing.

`Uniform2752OwnerRow` restated as `OwnerLink2` (the landed file is not edited). Two fields change.

**(1) `stops_cover`.** `Row.stops` is not a field: `FreshRetryRows.lean:32` defines it as `CarryPath.stops`, the policy
exhausting `p.step` over exactly `(data 0).offers = 722181` addresses with budget 14. `lst` at the root is
`(disc ..).take 722181` and can be shorter, which is part of `¬ Goodn`; then `lost` (`Alias29Refusal.lean:10`) is `true`
by its `[] => true` case with fewer than 14 refusals while the row still reads 722181 free table entries and need not
stop. So the cover is asked only on good samples: `stops_cover : ∀ ω, Goodn (g ω).1 → lost .. = true → r0.stops ω`, and
`row_covers` cases on `Goodn` first (not good goes to `short`).

**(2) `pres`.** The equality for all events forced `(·).1 ∘ g` onto all of `Orc Node Ans a`, and `orcT`
(`Alias29ColumnModelScan.lean:26`) puts at every join the full function on `Node × Node` (`Node = BitVec 129`), so `D`
would have to contain `c.ask` of every child pair. It is used once, for `¬ Goodn`, so it is now the single inequality
`pr (¬ Goodn (g ω).1) ≤ pr (¬ Goodn o)`. What `D` must cover for it to hold: `Goodn` reads the pairs the scan discovers
adaptively (the children of the nodes it reaches along `lst` and the table entries `p.2` it is asked for), so `D` must
contain `c.ask` of every pair the event `¬ Goodn` reads on some sample, and `c.ask` must be injective on those; the
inequality then follows by coupling the discovered coordinates (`pr_equiv` along the equivalence that splits them off,
`pr_fst` for the rest). It is a statement about the model and the row's table, not the machine.

**(3) Header correction.** `Uniform2752OwnerRow` says `nx = 436` and carries `53125`. Wrong: `data 0` has target 435,
`nx` the 34-digit literal `3200990800998976256042389329134010 = Alt131.NX 0` (this is `nHtx 0`, `nx_zero` in
`Uniform2752ScreenedLink0`), and carries `54398 = Alt131.CT 0` (`ct_zero`); `53125` is `Uniform2753Bridge.newCT 0`.

**(4) Joint satisfiability, witness.** `short := fun ω => ¬ Goodn (g ω).1`, with `g` the transport; then `short_iff` holds
by `Iff.rfl`, and `pres` is the inequality `pr (¬ Goodn ∘ g) ≤ pr (¬ Goodn)`, which holds with equality when `g` is
measure preserving on the discovered coordinates. What remains for `stops_cover` is the decoder identification, to be
stated as named hypotheses on the row (not proved here): the decoder of the row's policy (`Draw.decode`; the rule
`strict 0`) accepts exactly `gate 0 t screenedRanks` (`ok_iff_screened`, landed) and retries exactly on
`offer 4 t ∧ ¬ gate 0 t screenedRanks` (`refused_iff_screened`, landed); the address of the row is the first 722181
inputs of `lst`; the policy requests the constant `t`. Given these, a good sample whose `lost` holds has every one of
the 722181 reads refused or not offered, which is `r0.stops`.

Model against machine: `OwnerLink2` and the decoder identification are about the model and the row. The machine side
(`MsUFSpec`'s `none` is the model's `evalWithAnswerFn .. = none`) is not proved here. -/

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

structure OwnerLink2 {Ω : Type} [Fintype Ω] (r0 : Uniform2752.FreshRetry.Row Ω 0) (a : Shp)
    (t : ℕ) (s : Finset ℕ) where
  g : Ω → Space a
  pres : pr (fun ω : Ω => ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a (g ω).1) ≤
    pr (fun o : Orc Alias29.Shortage.Node Alias29.Shortage.Ans a =>
      ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a o)
  short_iff : ∀ ω, r0.short ω ↔ ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a (g ω).1
  stops_cover : ∀ ω, Goodn Alias29.Shortage.merkleNodeOf rsd a (g ω).1 →
    lost (gate (layer 4) t s) (offer 4 t) (g ω).2
      (lst Alias29.Shortage.merkleNodeOf rsd a (g ω).1) 14 = true → r0.stops ω

theorem ownerRow2_short_le {Ω : Type} [Fintype Ω] (r0 : Uniform2752.FreshRetry.Row Ω 0) {a : Shp}
    (ea : a = Alias29.Shortage.tr 4) {t : ℕ} {s : Finset ℕ} (L : OwnerLink2 r0 a t s) :
    pr r0.short ≤ ((Uniform2753.CountScreen.Rates.loss 0 : ℚ) : ℝ) := by
  subst ea
  have e1 : r0.short = fun ω : Ω =>
      ¬ Goodn Alias29.Shortage.merkleNodeOf rsd (Alias29.Shortage.tr 4) (L.g ω).1 :=
    funext fun ω => propext (L.short_iff ω)
  have e : Uniform2753.CountScreen.Rates.loss 0 = Uniform2752.Bridge.loss 0 := rfl
  rw [e1, e]
  exact L.pres.trans goodn_fits

theorem ownerRow2_fails_le {Ω : Type} [Fintype Ω] (r0 : Uniform2752.FreshRetry.Row Ω 0) {a : Shp}
    (ea : a = Alias29.Shortage.tr 4) {t : ℕ} {s : Finset ℕ} (L : OwnerLink2 r0 a t s) :
    pr r0.fails ≤ ((Uniform2752.CarryPath.share 0 : ℚ) : ℝ) :=
  Uniform2752.FreshRetry.Row.le r0 (by decide) (ownerRow2_short_le r0 ea L)

theorem row2_covers {Ω : Type} [Fintype Ω] (r0 : Uniform2752.FreshRetry.Row Ω 0) {a : Shp}
    {t : ℕ} {s : Finset ℕ} (L : OwnerLink2 r0 a t s) (ω : Ω)
    (hf : failSpaceRaw 4 t s a (L.g ω)) : r0.fails ω := by
  unfold Uniform2752.FreshRetry.Row.fails
  by_cases hg : Goodn Alias29.Shortage.merkleNodeOf rsd a (L.g ω).1
  · rcases hf with g | l
    · exact absurd hg g
    · exact Or.inr (L.stops_cover ω hg l)
  · exact Or.inl ((L.short_iff ω).2 hg)

/-- The model returns `none` on the sample of `ω` (screened judge): the row fails at `ω`. -/
theorem owner_row2_fails {Ω : Type} [Fintype Ω] (r0 : Uniform2752.FreshRetry.Row Ω 0) {t : ℕ}
    (L : OwnerLink2 r0 (shp (ftsShape 4)) t screenedRanks)
    (h : Hash) (c : Ctx) (ω : Ω) (hω : L.g ω = orcT h c (ftsShape 4) (limit 4) 0)
    (miss : evalWithAnswerFn h (fullUP c (Uniform2752.JudgeAll.judgeAll 0 t) (ftsShape 4) (limit 4)) = none) :
    r0.fails ω := by
  have hf := owner_none_covered_screened_free h c t miss
  rw [← hω] at hf
  exact row2_covers r0 L ω hf

/-- The `first` field of a `Visit` whose row 0 carries the link; rows 1 to 3 stay parameters. -/
theorem first_of_link2 {Ω : Type} [Fintype Ω]
    (row : (i : Fin 4) → Uniform2752.FreshRetry.Row Ω i.val)
    {a : Shp} (ea : a = Alias29.Shortage.tr 4) {t : ℕ} {s : Finset ℕ} (L : OwnerLink2 (row 0) a t s) :
    pr (row 0).short ≤ ((Uniform2753.CountScreen.Rates.loss 0 : ℚ) : ℝ) :=
  ownerRow2_short_le (row 0) ea L

#print axioms ownerRow2_short_le
#print axioms ownerRow2_fails_le
#print axioms row2_covers
#print axioms owner_row2_fails
#print axioms first_of_link2
end
end Alias29.Shortage.Keys.Family
