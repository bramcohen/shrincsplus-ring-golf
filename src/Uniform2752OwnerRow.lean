import Uniform2752OwnerCovers
import FreshRetryRows
import Uniform2752Judge

/-! Statement and proofs; built by the lead before landing.

Row 0 of `Uniform2752.FreshRetry` from the model of the layer-0 search, for the 2,752 (screened) judge.

**(1) The check record.** `Check 4` records come from `Alias29.Shortage.Keys.Family.test`
(`Alias29ColumnFamilyCheck`): `test i l hl he n` has `t := n % htCarryT l` and `s := ranks l` BY DEFINITION, and
`Alias29ColumnFamilyProduce.tests` uses it with `he : layer 4 = 0`. So `ownerCheck n := test 4 0 _ _ n` has
`(ownerCheck n).s = ranks (layer 4)` by `rfl` (`ownerCheck_s`) and `owner_none_covered_canonical` is
`owner_none_covered` with no hypothesis on the record. That statement is about the OLD judge
`judge 4 t = accU (skipOK (layer 4)) (layer 4) t`; `judge_owner` records it for `cr < htCarryT 0`.

**(2) The judge at l = 0 at the candidate is the Screened one, not skipOK.** `Uniform2752.JudgeAll.judgeAll l t`
(`Uniform2752Judge.lean:29`) is `Uniform2752.ScreenedJudge.judge l t` (`Uniform2752ScreenedJudge.lean:34`, with `screenOK`
at line 30) for `l < 2`; `judgeAll_ok_iff` / `judgeAll_bad_iff` (`Uniform2752Judge.lean:123`, `:138`, no hypothesis) give
its accepted and refused answers: cutoff `K_HIT_144 * carryT l * nHtx l`, carry `= t`, and
`(Uniform2752.CountScreen.layer l).Screened (unrank .. (hWotsX a % nHtx l))`. `Uniform2752SearchLink.lean:33-34` says
`skipOK` differs from `Screened` in its counts at all four layers, so at l = 0 the judge changed. The sizes did not:
`old_tables_agree_low` (`Uniform2752SignerTables.lean:133`) has `htV 0` and the carry table equal to the 2,752 ones, and
`nHtx l = newNX l` (`:64`) is the row's word count (`nHtx_card`, `:99`). Hence `ranks 0` (old) is NOT the accepted rank
set at the candidate; the accepted set is `screenedRanks` below. `owner_none_covered` as landed does not apply to
`judgeAll 0 t`; the statement for it is `owner_none_covered_screened`, with ONE named hypothesis structure
`ScreenedLink t` (the two lemmas `ok_iff` / `refused_iff` of `Alias29ColumnFamilyCheck`, for the screened judge and the
set `screenedRanks`). `ScreenedLink t` follows from `judgeAll_ok_iff` / `judgeAll_bad_iff` plus four closed equalities
between the signer's constants and the row's: `Alt131.NX 0 = nHtx 0`, `Alt131.CT 0 = carryT 0`, `KH = K_HIT_144`, and
`hWotsX a = a.toNat % 2 ^ 144`; none is proved here. Everything after it (`not_found_screened`) is the proof of
`not_found` with `unfailed` (`Alias29ColumnFamilyUnfailed`), which takes any `G B` with `A.ok ↔ G`, `A.bad ↔ B ∧ ¬ G`.

**(3) The row.** `Row.le` (`FreshRetryRows`): `pr r.short ≤ loss i → pr r.fails ≤ share i`; its scan term
(`pr r.stops ≤ CarryPath.baseline i 0 (data i).offers 14`, via `CarryPath.signer_probability`) is proved inside from the
row's own fields. Every `FreshRetry.Visit` on main is on `Ω = D → BitVec 256` while `goodn_fits` is on
`Orc Node Ans (tr 4)`, so the transport is ONE structure `OwnerLink r0 a t s` (`a = tr 4` by the separate `ea`; no
definition unfolds `shp (ftsShape 4)`):
* `g : Ω → Space a` the map (natural candidate `h ↦ orcT h c (ftsShape 4) (limit 4) 0`);
* `pres`: `pr (P ∘ (g ·).1) = pr P` for every event `P` on `Orc Node Ans a` (the marginal on the tree only);
* `short_iff`: `r0.short ω ↔ ¬ Goodn (g ω).1` (the shortage of the row is the lazy-phase shortage);
* `stops_cover`: `lost (gate (layer 4) t s) (offer 4 t) (g ω).2 (lst ..) 14 = true → r0.stops ω`, the identification of
  `failSpace`'s refusal event (which includes the 14-refusal cap) with the row's `stops`.
From it: `ownerRow_short_le : pr r0.short ≤ loss 0`, `ownerRow_fails_le : pr r0.fails ≤ share 0`, `row_covers` (failSpace at
`g ω` gives `r0.fails ω`), `owner_row_fails` (model `none` on the sample of `ω` gives `r0.fails ω`, for the screened
judge) and `first_of_link`, the `first` field of a `Visit` whose row 0 is `r0` (rows 1 to 3 stay parameters).

**Accounting.** `loss 0` pays only `¬ Goodn` (via `goodn_fits`); `baseline 0 offers 14` (inside `Row.le`) pays the `lost`
event through `stops_cover`. The alternative route, `Keys.perTree` / `rootFail` against `1 / (2 ^ B - 1)` per tree
(`Alias29ColumnTreeKeys`), charges the same empty-root event through the old `Fulln` accounting; it is NOT used here, so
the two budgets are not both claimed.

**What `pres` needs.** The map `h ↦ orcT h c (ftsShape 4) (limit 4) 0` is a coordinate selection: `c.ask` injective on the
addresses read at layer 0, those addresses inside `D`, uniform independent coordinates. Closest lemmas on main: `pr_equiv`
(an equivalence), `pr_fst` (a projection), both `Alias29PortProb`; `Alias29ColumnTreeKeys.parse`
(`(Block i → Ans) ≃ Space (tr i)`) is the equivalence for the tree's own addresses. No general push-forward `pr_map`.

**Scan and template.** The concrete scan is `Alias29Concrete.fullScan := scan merkleNodeOf rsd`; the theorem to cite is
`Alias29Concrete.scan_miss`. (`Uniform2752OwnerShortage`'s header says its scan hypothesis is used with an instance in
`Alias29Miss`; the instance is `fullScan`; the landed file is not edited.) `Alias29ColumnMiss.hasOffer` / `topFailure` show
at `tr 3` that an empty offered list gives `¬ Fulln fullScan`; `not_found` goes through `unfailed` instead, which turns the
model's `none` directly into `¬ Goodn ∨ lost`; the `lost` disjunct is the counterpart of `hasOffer`'s empty list.

**Hypotheses that remain.** MODEL: `OwnerLink` (`g`, `pres`, `short_iff`, `stops_cover`). MODEL/MACHINE constants:
`ScreenedLink t` (the four closed equalities above). MACHINE: `MsUFSpec`'s `none` outcome is the model's
`evalWithAnswerFn .. = none` (the contract), not proved here.

**Joint satisfiability.** `OwnerLink` is satisfiable on `Ω = Space a` with `g = id`, `pres` by `pr_fst`, `short_iff` for
`r0.short := ¬ Goodn ..`, and `r0.stops := lost ..`. `ScreenedLink t` is satisfiable when the four constants agree
(`nHtx_card`, `old_tables_agree_low`, and the stage rows `Uniform2752.CountScreen.data 0` fix `nx = 436`, carries `= 53125`). -/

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

/-- The canonical check record of layer 0: the check the family uses at `i = 4`. -/
def ownerCheck (n : ℕ) : Check 4 := test 4 0 (by norm_num) (by decide) n

theorem ownerCheck_s (n : ℕ) : (ownerCheck n).s = ranks (layer 4) := rfl

theorem ownerCheck_t (n : ℕ) : (ownerCheck n).t = n % Pre.htCarryT 0 := rfl

theorem judge_owner (cr : ℕ) (h : cr < Pre.htCarryT 0) :
    judge 4 (ownerCheck cr).t = accU (skipOK 0) 0 cr := by
  have e : cr % Pre.htCarryT 0 = cr := Nat.mod_eq_of_lt h
  unfold judge
  rw [ownerCheck_t, e]
  rfl

/-- `owner_none_covered` for the canonical record, with no hypothesis on it (old judge). -/
theorem owner_none_covered_canonical (h : Hash) (c : Ctx) (n : ℕ)
    (miss : evalWithAnswerFn h (fullUP c (judge 4 (ownerCheck n).t) (ftsShape 4) (limit 4)) = none) :
    failSpace 4 (ownerCheck n) (shp (ftsShape 4)) (orcT h c (ftsShape 4) (limit 4) 0) :=
  owner_none_covered h c (ownerCheck n) (ownerCheck_s n) miss

theorem goodn_fits_of_eq {a : Shp} (ea : a = Alias29.Shortage.tr 4) :
    pr (fun o : Orc Alias29.Shortage.Node Alias29.Shortage.Ans a =>
      ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a o) ≤ ((Uniform2752.Bridge.loss 0 : ℚ) : ℝ) := by
  subst ea
  exact goodn_fits

/-- The ranks the screened judge accepts at layer 0: the screened words of the 2,752 row. -/
def screenedRanks : Finset ℕ :=
  (Finset.range (Uniform2752.SignerTables.nHtx 0)).filter fun r =>
    (Uniform2752.CountScreen.layer 0).Screened
      (Uniform2752.CountScreen.unrank (Uniform2752.CountScreen.layer 0) r)

/-- The failure event of `failSpace`, for plain data `t`, `s` instead of a `Check` record. -/
def failSpaceRaw (i t : ℕ) (s : Finset ℕ) (a : Shp) (p : Space a) : Prop :=
  ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a p.1 ∨
  lost (gate (layer i) t s) (offer i t) p.2
    (lst Alias29.Shortage.merkleNodeOf rsd a p.1) 14 = true

theorem failSpace_iff_raw (i : ℕ) (x : Check i) (a : Shp) (p : Space a) :
    failSpace i x a p ↔ failSpaceRaw i x.t x.s a p := Iff.rfl

/-- The two lemmas `ok_iff` / `refused_iff` (`Alias29ColumnFamilyCheck`) for the screened judge at layer 0. -/
structure ScreenedLink (t : ℕ) : Prop where
  ok_iff : ∀ v : Alias29.Shortage.Ans,
    (Uniform2752.JudgeAll.judgeAll 0 t).ok v = true ↔ gate (layer 4) t screenedRanks v = true
  refused_iff : ∀ v : Alias29.Shortage.Ans,
    (Uniform2752.JudgeAll.judgeAll 0 t).bad v = true ↔
      offer 4 t v = true ∧ gate (layer 4) t screenedRanks v ≠ true

theorem not_found_screened (h : Hash) (c : Ctx) (t : ℕ) (L : ScreenedLink t)
    (tt : Tr) (wf : WFt tt) (br : Replay.branch tt = true)
    (miss : evalWithAnswerFn h (fullUP c (Uniform2752.JudgeAll.judgeAll 0 t) tt (limit 4)) = none) :
    failSpaceRaw 4 t screenedRanks (shp tt) (orcT h c tt (limit 4) 0) := by
  cases tt with
  | tip => contradiction
  | join b n l r =>
    unfold failSpaceRaw
    by_contra! no
    exact SearchP.unfailed h c (Uniform2752.JudgeAll.judgeAll 0 t) _ _ L.ok_iff L.refused_iff
      wf no.1 (by simpa using no.2) miss

/-- If the model's layer-0 search returns `none` under the screened judge, the shortage of the lazy phase
happens or every offered root input is refused. -/
theorem owner_none_covered_screened (h : Hash) (c : Ctx) (t : ℕ) (L : ScreenedLink t)
    (miss : evalWithAnswerFn h (fullUP c (Uniform2752.JudgeAll.judgeAll 0 t) (ftsShape 4) (limit 4)) = none) :
    failSpaceRaw 4 t screenedRanks (shp (ftsShape 4)) (orcT h c (ftsShape 4) (limit 4) 0) := by
  obtain ⟨_, hw, hb⟩ := treeFacts (i := 4) (by norm_num) (by norm_num)
  have e : model 4 = ftsShape 4 := by
    unfold model
    rw [if_neg (by norm_num)]
  rw [e] at hw hb
  exact not_found_screened h c t L (ftsShape 4) hw hb miss

/-- The transport of the row's sample space to the model's, with the identification of the row's events. -/
structure OwnerLink {Ω : Type} [Fintype Ω] (r0 : Uniform2752.FreshRetry.Row Ω 0) (a : Shp)
    (t : ℕ) (s : Finset ℕ) where
  g : Ω → Space a
  pres : ∀ P : Orc Alias29.Shortage.Node Alias29.Shortage.Ans a → Prop,
    pr (fun ω => P (g ω).1) = pr P
  short_iff : ∀ ω, r0.short ω ↔ ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a (g ω).1
  stops_cover : ∀ ω,
    lost (gate (layer 4) t s) (offer 4 t) (g ω).2
      (lst Alias29.Shortage.merkleNodeOf rsd a (g ω).1) 14 = true → r0.stops ω

theorem ownerRow_short_le {Ω : Type} [Fintype Ω] (r0 : Uniform2752.FreshRetry.Row Ω 0) {a : Shp}
    (ea : a = Alias29.Shortage.tr 4) {t : ℕ} {s : Finset ℕ} (L : OwnerLink r0 a t s) :
    pr r0.short ≤ ((Uniform2753.CountScreen.Rates.loss 0 : ℚ) : ℝ) := by
  subst ea
  have e1 : r0.short = fun ω : Ω =>
      ¬ Goodn Alias29.Shortage.merkleNodeOf rsd (Alias29.Shortage.tr 4) (L.g ω).1 :=
    funext fun ω => propext (L.short_iff ω)
  have h2 := L.pres (fun o => ¬ Goodn Alias29.Shortage.merkleNodeOf rsd (Alias29.Shortage.tr 4) o)
  have e : Uniform2753.CountScreen.Rates.loss 0 = Uniform2752.Bridge.loss 0 := rfl
  rw [e1, e]
  exact h2.le.trans goodn_fits

theorem ownerRow_fails_le {Ω : Type} [Fintype Ω] (r0 : Uniform2752.FreshRetry.Row Ω 0) {a : Shp}
    (ea : a = Alias29.Shortage.tr 4) {t : ℕ} {s : Finset ℕ} (L : OwnerLink r0 a t s) :
    pr r0.fails ≤ ((Uniform2752.CarryPath.share 0 : ℚ) : ℝ) :=
  Uniform2752.FreshRetry.Row.le r0 (by decide) (ownerRow_short_le r0 ea L)

theorem row_covers {Ω : Type} [Fintype Ω] (r0 : Uniform2752.FreshRetry.Row Ω 0) {a : Shp}
    {t : ℕ} {s : Finset ℕ} (L : OwnerLink r0 a t s) (ω : Ω)
    (hf : failSpaceRaw 4 t s a (L.g ω)) : r0.fails ω := by
  unfold Uniform2752.FreshRetry.Row.fails
  rcases hf with g | l
  · exact Or.inl ((L.short_iff ω).2 g)
  · exact Or.inr (L.stops_cover ω l)

/-- The model returns `none` on the sample of `ω` (screened judge): the row fails at `ω`. -/
theorem owner_row_fails {Ω : Type} [Fintype Ω] (r0 : Uniform2752.FreshRetry.Row Ω 0) {t : ℕ}
    (L : OwnerLink r0 (shp (ftsShape 4)) t screenedRanks) (K : ScreenedLink t)
    (h : Hash) (c : Ctx) (ω : Ω) (hω : L.g ω = orcT h c (ftsShape 4) (limit 4) 0)
    (miss : evalWithAnswerFn h (fullUP c (Uniform2752.JudgeAll.judgeAll 0 t) (ftsShape 4) (limit 4)) = none) :
    r0.fails ω := by
  have hf := owner_none_covered_screened h c t K miss
  rw [← hω] at hf
  exact row_covers r0 L ω hf

/-- The `first` field of a `Visit` whose row 0 carries the link; rows 1 to 3 stay parameters. -/
theorem first_of_link {Ω : Type} [Fintype Ω] (row : (i : Fin 4) → Uniform2752.FreshRetry.Row Ω i.val)
    {a : Shp} (ea : a = Alias29.Shortage.tr 4) {t : ℕ} {s : Finset ℕ} (L : OwnerLink (row 0) a t s) :
    pr (row 0).short ≤ ((Uniform2753.CountScreen.Rates.loss 0 : ℚ) : ℝ) :=
  ownerRow_short_le (row 0) ea L

#print axioms ownerCheck_s
#print axioms judge_owner
#print axioms owner_none_covered_canonical
#print axioms goodn_fits_of_eq
#print axioms not_found_screened
#print axioms owner_none_covered_screened
#print axioms ownerRow_short_le
#print axioms ownerRow_fails_le
#print axioms row_covers
#print axioms owner_row_fails
#print axioms first_of_link
end
end Alias29.Shortage.Keys.Family
