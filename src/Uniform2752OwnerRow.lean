import Uniform2752OwnerCovers
import FreshRetryRows

/-! Statement and proofs; built by the lead before landing.

Row 0 of `Uniform2752.FreshRetry` from the model of the layer-0 search.

**(1) The check record.** `Check 4` records come from `Alias29.Shortage.Keys.Family.test` (`Alias29ColumnFamilyCheck`):
`test i l hl he n` has `t := n % htCarryT l` and `s := ranks l` BY DEFINITION; it is the `tests` field of the family's
`Source` (`Alias29ColumnFamilySource`), so it is the check the layer-0 table uses. `ownerCheck n := test 4 0 _ _ n`
(`layer 4 = 0`) has `(ownerCheck n).s = ranks (layer 4)` by `rfl` (`ownerCheck_s`), and for `cr < htCarryT 0`
its judge is `accU (skipOK 0) 0 cr`, the judge of `MsUFSpec` (`judge_owner`). So `owner_none_covered_canonical`
is `owner_none_covered` with no hypothesis on `x`: the hypothesis `x.s = ranks (layer 4)` of `Uniform2752OwnerCovers`
is discharged for the canonical record, and it is a fact about the model.

**(2) The row.** `Row.le` (`FreshRetryRows`) is
`theorem Row.le (r : Row Ω i) (hi : i < 4) (hs : pr r.short ≤ loss i) : pr r.fails ≤ share i`; its `scan` bound
(`pr r.stops ≤ baseline`, via `CarryPath.signer_probability`) is proved inside from the row's own fields
(`address`, `policy`, `init`, `split`), so the row supplies no further hypothesis; only `hs` is needed.
Every `FreshRetry.Visit` consumed on main is on `Ω = D → BitVec 256` (redrawn table coordinates of one fresh place),
while `goodn_fits` lives on `Orc Node Ans (tr 4)`; so the row needs a transport, stated as ONE structure
`OwnerLink r0`: a map `g : Ω → Space a4` (natural candidate: `h ↦ orcT h c (ftsShape 4) (limit 4) 0`, with
`a4 := shp (ftsShape 4)` equal to `tr 4`, `a4_eq`), measure preservation `pr (P ∘ g) = pr P` for every event `P`
(`pres`), and the cover `r0.short ω → ¬ Goodn (g ω).1` (`short_cover`). From it `ownerRow_short_le` proves `hs`
(`pres`, `pr_fst`, `goodn_fits`), `ownerRow_fails_le` applies `Row.le`, and `first_of_row` is the `first` field of a
`Visit` whose row 0 has this row's short event (rows 1 to 3 stay parameters). The step `none → fails` is `row_covers`
under `NoneCover`: the converse `¬ Goodn (g ω) → r0.short ω` and `lost (g ω) → r0.stops ω`.

**What proving `pres` needs.** The map `h ↦ orcT h c (ftsShape 4) (limit 4) 0` is a coordinate selection, so
`pres` follows from: `c.ask` injective on the addresses read at layer 0 (`AskInjAt`, as in `search2_nodup`), those
addresses inside `D` (`OpenSpace`), and uniform independent coordinates of `D → BitVec 256`. The closest existing
push-forward lemmas are `pr_equiv` (an equivalence) and `pr_fst` (a projection), both in `Alias29PortProb`; a
coordinate selection is a projection after an equivalence that splits the read coordinates from the rest, which is
what `Alias29ColumnTreeKeys.parse` (`(Block i → Ans) ≃ Space (tr i)`) provides for the tree's own addresses.
No `pr_map` for a general measure-preserving map exists in the Port files.

**The scan and the empty-root template.** The concrete scan is `Alias29Concrete.fullScan := scan merkleNodeOf rsd`.
(The header of `Uniform2752OwnerShortage` says its `Scan` hypothesis is used with an instance in `Alias29Miss`; the
instance is `fullScan`, and the theorem to cite is `Alias29Concrete.scan_miss`; that landed file is not edited.)
`Alias29ColumnMiss.hasOffer` / `topFailure` show, at `tr 3`, that an empty offered list gives `¬ Fulln fullScan`
(`emptyTop`). `owner_none_covered` does not go through `Fulln`: it uses `not_found`
(`Alias29ColumnFamilyExactCut`), which turns the model's `none` directly into `failSpace`, i.e. `¬ Goodn` or `lost`;
the two routes agree on the shortage side (`Goodn` against `Fulln`, bridged by `sparse_error`) and `hasOffer` is the
`Fulln`-side counterpart of the `lost` disjunct.

**(3) Hypotheses that remain, and what each is about.**
* `OwnerLink` (`g`, `pres`, `short_cover`): the transport of the row's sample space to the model's; about the model and
  the row's table, not the machine.
* `NoneCover`: the row's `short` is the lazy-phase shortage and its policy refuses what the judge refuses (`ok_iff` / `refused_iff` give the judge side at the old
  ranks; `Uniform2752SearchLink` records that 2,752 needs the screened ranks). About the model and the policy.
* The machine side: `MsUFSpec`'s `none` outcome is the model's `evalWithAnswerFn .. = none`; the content of the
  contract, a fact about the machine, not proved here.

**Joint satisfiability.** `OwnerLink` is satisfiable when `Ω = Space a4` with `g = id`, `pres` by `rfl` and
`short_cover` for `r0.short := ¬ Goodn ..`; `NoneCover` holds when `r0.short` is the lazy-phase shortage and `r0.stops` the lost event. The canonical
record exists (`ownerCheck`). -/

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

/-- `owner_none_covered` for the canonical record, with no hypothesis on it. -/
theorem owner_none_covered_canonical (h : Hash) (c : Ctx) (n : ℕ)
    (miss : evalWithAnswerFn h (fullUP c (judge 4 (ownerCheck n).t) (ftsShape 4) (limit 4)) = none) :
    failSpace 4 (ownerCheck n) (shp (ftsShape 4)) (orcT h c (ftsShape 4) (limit 4) 0) :=
  owner_none_covered h c (ownerCheck n) (ownerCheck_s n) miss

/-- The refused-everything event of `failSpace`. -/
def lostEvt (i : ℕ) (x : Check i) (a : Shp) (p : Space a) : Prop :=
  lost (gate (layer i) x.t x.s) (offer i x.t) p.2
    (lst Alias29.Shortage.merkleNodeOf rsd a p.1) 14 = true

theorem failSpace_iff (i : ℕ) (x : Check i) (a : Shp) (p : Space a) :
    failSpace i x a p ↔ (¬ Goodn Alias29.Shortage.merkleNodeOf rsd a p.1 ∨ lostEvt i x a p) :=
  Iff.rfl

theorem goodn_fits_of_eq {a : Shp} (ea : a = Alias29.Shortage.tr 4) :
    pr (fun o : Orc Alias29.Shortage.Node Alias29.Shortage.Ans a =>
      ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a o) ≤ ((Uniform2752.Bridge.loss 0 : ℚ) : ℝ) := by
  subst ea
  exact goodn_fits

#print axioms owner_none_covered_canonical
#print axioms goodn_fits_of_eq
end
end Alias29.Shortage.Keys.Family

namespace Uniform2752.OwnerRow
open Finset ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage.Keys.Family Alias29.SearchCost
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open Uniform2752.FreshRetry
open Uniform2753.CountScreen.Rates (loss)
open scoped Classical

/-- The tree the model of the layer-0 search runs. -/
noncomputable def a4 : Shp := shp (ftsShape 4)

theorem a4_eq : a4 = Alias29.Shortage.tr 4 := Uniform2752.OwnerTreeFacts.fts_is_tr 4 le_rfl (by norm_num)

/-- The transport of the row's sample space to the model's: the map, measure preservation, and the cover of
the row's shortage event by the failure of the lazy phase. -/
structure OwnerLink {Ω : Type} [Fintype Ω] (r0 : Row Ω 0) where
  g : Ω → Space a4
  pres : ∀ P : Space a4 → Prop, pr (fun ω => P (g ω)) = pr P
  short_cover : ∀ ω, r0.short ω → ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a4 (g ω).1

variable {Ω : Type} [Fintype Ω]

theorem ownerRow_short_le (r0 : Row Ω 0) (L : OwnerLink r0) :
    pr r0.short ≤ (loss 0 : ℝ) := by
  have h1 : pr (fun ω : Ω => ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a4 (L.g ω).1) =
      pr (fun p : Space a4 => ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a4 p.1) :=
    L.pres (fun p : Space a4 => ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a4 p.1)
  have h2 : pr (fun p : Space a4 => ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a4 p.1) =
      pr (fun o : Orc Alias29.Shortage.Node Alias29.Shortage.Ans a4 =>
        ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a4 o) :=
    pr_fst (fun o : Orc Alias29.Shortage.Node Alias29.Shortage.Ans a4 =>
      ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a4 o)
  refine (pr_mono L.short_cover).trans ?_
  rw [h1, h2]
  exact goodn_fits_of_eq a4_eq

/-- Row 0 of `FreshRetry`: its failure probability is at most the first strict share. -/
theorem ownerRow_fails_le (r0 : Row Ω 0) (L : OwnerLink r0) :
    pr r0.fails ≤ (CarryPath.share 0 : ℝ) :=
  Row.le r0 (by decide) (ownerRow_short_le r0 L)

/-- What the row must satisfy for the model's `none` to be a failure of the row: the lazy-phase shortage is the
row's `short` (converse of `short_cover`), and the row's policy refuses what the judge refuses. -/
def NoneCover (r0 : Row Ω 0) (L : OwnerLink r0) (x : Check 4) : Prop :=
  (∀ ω : Ω, ¬ Goodn Alias29.Shortage.merkleNodeOf rsd a4 (L.g ω).1 → r0.short ω) ∧
  (∀ ω : Ω, lostEvt 4 x a4 (L.g ω) → r0.stops ω)

/-- If the model returns `none` on the sample of `ω`, the row fails at `ω`. -/
theorem row_covers (r0 : Row Ω 0) (L : OwnerLink r0) (n : ℕ) (hc : NoneCover r0 L (ownerCheck n))
    (h : Hash) (c : Ctx) (ω : Ω) (hω : L.g ω = orcT h c (ftsShape 4) (limit 4) 0)
    (miss : evalWithAnswerFn h (fullUP c (judge 4 (ownerCheck n).t) (ftsShape 4) (limit 4)) = none) :
    r0.fails ω := by
  have hf := owner_none_covered_canonical h c n miss
  rw [← hω] at hf
  rcases (failSpace_iff 4 (ownerCheck n) a4 (L.g ω)).1 hf with g | l
  · exact Or.inl (hc.1 ω g)
  · exact Or.inr (hc.2 ω l)

/-- The `first` field of a `Visit` whose row 0 is `r0`. -/
theorem first_of_row (r0 : Row Ω 0) (L : OwnerLink r0) (row : (i : Fin 4) → Row Ω i.val)
    (h0 : (row 0).short = r0.short) : pr (row 0).short ≤ (loss 0 : ℝ) := by
  rw [h0]
  exact ownerRow_short_le r0 L

#print axioms ownerRow_short_le
#print axioms ownerRow_fails_le
#print axioms row_covers
#print axioms first_of_row
end Uniform2752.OwnerRow
