import Uniform2752OwnerTreeFacts
import Uniform2752SignerShapes
import Uniform2752Profiles
import Alias29ColumnFamilyExactCut
import Alias29Scan

/-! Statement and proofs; built by the lead before landing.

`OwnerCovers` for the model of the sign image's layer-0 search, and the 2,752 table trees.

**(0) The 2,752 table tree is the searched tree.** `ftsShape2752 u` (`Uniform2752SignerShapes`) and
`ftsShape2752P u` (`Uniform2752Profiles`) differ from `ftsShape u` only in the root width table
(`mTop2752` against `mTop`) and in the cap table (`mCap2752` against `mCap`); at table `4` both agree
(`mTop2752 4 = mTop 4 = 722181`, `profiles2752` row 4 = `Alias29.Cycles.profiles` row 4). So
`ftsShape2752 u = ftsShape u` and `ftsShape2752P u = ftsShape u` for every `u` (`fts2752_eq`,
`fts2752P_eq`, by induction on the height), and `fts2752_is_tr`, `fts2752P_is_tr` give
`shp (ftsShape2752 u) = tr u` for `4 ≤ u ≤ 6` through `Uniform2752.OwnerTreeFacts.fts_is_tr`. The theorems of
`Uniform2752OwnerShortage` therefore apply to the candidate's layer 0 as well as to the existing image.

**(1) The concrete event.** The model of the layer-0 search is `fullUP c (judge 4 x.t) (ftsShape 4) (limit 4)`
(`Alias29SrSpec`, the term in `MsUFSpec`'s conclusion), for a hash `h` and a record `x : Check 4`; "the search returns
`none`" is `evalWithAnswerFn h (fullUP ..) = none` (`x10 = 0` in `MsUFSpec`). Its sample is
`orcT h c (ftsShape 4) (limit 4) 0 : Space (shp (ftsShape 4))` (`Alias29ColumnModelScan`), with
`shp (ftsShape 4) = tr 4`.

**(2) What covers it, and what is proved.** `owner_none_covered`: for every `h`, `c` and `x : Check 4` with
`x.s = ranks (layer 4)`, `none` implies `failSpace 4 x (shp (ftsShape 4)) (orcT ..)`, that is
`¬ Goodn merkleNodeOf rsd a o.1 ∨ lost .. = true` (`failSpace`, `Alias29ColumnFamilyExactCut`; the deterministic
step `not_found`, with `WFt` and `branch` from `treeFacts`). The two disjuncts are two different rows:
* `¬ Goodn`: a list is too short or two nodes agree. This is the shortage event, and it is the `short` of
  `owner_loss`. `goodn_fail_tight` bounds it by `23 / 2 ^ 36 + 1 / 2 ^ 86` (`good_fail`, then `sparse_error` with
  `err4_tight` and `sq (tr 4) ≤ 2 ^ 40`, exactly as `Alias29Scan.sparse_bound` does with `quant 4`), and
  `goodn_fits` states `≤ Bridge.loss 0`. No `covers` hypothesis is needed for this event: the bound is on `¬ Goodn`
  itself. `Goodn` is the notion the model uses, not `Fulln` of `scan`; `sparse_error` is the bridge (a collision
  term `sq / 2 ^ 126`).
* `lost`: every offered root input is refused by the judge. This is not a shortage; it is the scan term of `Row.le`
  (`CarryPath.baseline`), not charged to `loss 0`. Its probability count is in `Alias29ColumnFamilyBounds`; nothing
  is claimed here.
So in the notation of `owner_loss`, `owner := ¬ Goodn`, the `none` event is covered by `owner ∨ lost`, and the
`collision` event of `owner_loss` is not used for this cover (the twin case is inside `Goodn`).

**(3) The missing statement, named.** The single hypothesis left is `x.s = ranks (layer 4)` (a fact about the check
record of the model, provable from the Sr definitions: it is the hypothesis `s` of `not_found`). The step from the
machine to the model, `MsUFSpec`'s `none` outcome to `evalWithAnswerFn .. = none`, is the content of `MsUFSpec`
itself (the machine, not the model). Not proved here: the bound on `lost` as a probability, and the
`Space`-level event identification with a given `Row` of `FreshRetry`.

**(4) Does `failed_le` with `err4_tight` already give the row bound?** `Alias29Miss.failed_le` concludes
`pr (failed D A i) ≤ 1 / 2 ^ (B (layer i))` for `failed D A i = ¬ Fulln D (tr i) o.1 ∨ ∀ a ∈ D.I .., A (o.2 a) ≠ true`,
a different event from `failSpace` (it uses `Fulln` of an abstract `Scan D`, and the rejection of the root inputs).
It already holds at `i = 4` with `quant 4 = 135 / 2 ^ 36` (`miss_check` is decided on main), so replacing
`quant 4` by `23 / 2 ^ 36` changes no conclusion of `failed_le`; the tighter number matters where the shortage is
charged against `loss 0` separately (`owner_loss_scan`, `goodn_fits`), which is what is proved above.

**Joint satisfiability.** The statements are about definitions of main. `owner_none_covered` is a consequence of
`not_found`, which main proves; its hypotheses are satisfiable (the check records with `x.s = ranks (layer 4)` are
those of `treeFacts`' instances). The bound `goodn_fail_tight` is a closed inequality. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

namespace Uniform2752.OwnerCovers
open Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr
open Uniform2752.SignerShapes Uniform2752.Profiles

theorem mTop_four : mTop2752 4 = mTop 4 := rfl

theorem mCap_four (d : ℕ) : mCap2752 4 d = mCap 4 d := rfl

theorem fts2752_shape (nd : ℕ) : ∀ (m d i : ℕ), shape2752 4 nd m d i = shape 4 nd m d i
  | 0, d, i => by simp only [shape2752, shape]
  | m + 1, d, i => by
    simp only [shape2752, shape]
    rw [mTop_four, fts2752_shape nd m (d + 1) (2 * i), fts2752_shape nd m (d + 1) (2 * i + 1)]

theorem fts2752P_shape (nd : ℕ) : ∀ (m d i : ℕ), shape2752P 4 nd m d i = shape 4 nd m d i
  | 0, d, i => by simp only [shape2752P, shape]
  | m + 1, d, i => by
    simp only [shape2752P, shape]
    rw [mTop_four, mCap_four, fts2752P_shape nd m (d + 1) (2 * i), fts2752P_shape nd m (d + 1) (2 * i + 1)]

theorem fts2752_eq (u : ℕ) : ftsShape2752 u = ftsShape u := fts2752_shape (2 ^ u) u 0 0

theorem fts2752P_eq (u : ℕ) : ftsShape2752P u = ftsShape u := fts2752P_shape (2 ^ u) u 0 0

theorem fts2752_is_tr (u : ℕ) (h4 : 4 ≤ u) (h6 : u ≤ 6) :
    Alias29.Images.FieldTree.Sr.Signer.shp (ftsShape2752 u) = Alias29.Shortage.tr u := by
  rw [fts2752_eq]; exact Uniform2752.OwnerTreeFacts.fts_is_tr u h4 h6

theorem fts2752P_is_tr (u : ℕ) (h4 : 4 ≤ u) (h6 : u ≤ 6) :
    Alias29.Images.FieldTree.Sr.Signer.shp (ftsShape2752P u) = Alias29.Shortage.tr u := by
  rw [fts2752P_eq]; exact Uniform2752.OwnerTreeFacts.fts_is_tr u h4 h6

#print axioms fts2752_is_tr
#print axioms fts2752P_is_tr
end Uniform2752.OwnerCovers

namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External.Experiment Alias29.SearchCost
open Alias29.Images
noncomputable section
open OracleComp OracleSpec FieldTree FieldTree.Sr FieldTree.Sr.Signer
open scoped Classical

/-- The shortage event of the lazy phase of the layer-0 search: at most `23 / 2 ^ 36 + 1 / 2 ^ 86`. -/
theorem goodn_fail_tight :
    pr (fun o : Orc Alias29.Shortage.Node Alias29.Shortage.Ans (Alias29.Shortage.tr 4) =>
      ¬ Goodn Alias29.Shortage.merkleNodeOf Alias29.Shortage.rsd (Alias29.Shortage.tr 4) o) ≤
      (23 : ℝ) / 2 ^ 36 + 1 / 2 ^ 86 := by
  refine (good_fail Alias29.Shortage.merkleNodeOf Alias29.Shortage.rsd _ Alias29.Shortage.share_merkle _
    (Alias29.Shortage.wf 4 (by norm_num)) (Alias29.Shortage.bal 4 (by norm_num))).trans
    ((Alias29.Shortage.sparse_error _).trans (add_le_add Alias29.Shortage.err4_tight ?_))
  have hm : (Alias29.Shortage.sq (Alias29.Shortage.tr 4) : ℝ) ≤ 2 ^ 40 := by
    exact_mod_cast (Alias29.Shortage.checked 4 (by norm_num)).2.1
  exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans (by norm_num)

theorem goodn_fits :
    pr (fun o : Orc Alias29.Shortage.Node Alias29.Shortage.Ans (Alias29.Shortage.tr 4) =>
      ¬ Goodn Alias29.Shortage.merkleNodeOf Alias29.Shortage.rsd (Alias29.Shortage.tr 4) o) ≤
      ((Uniform2752.Bridge.loss 0 : ℚ) : ℝ) := by
  refine goodn_fail_tight.trans ?_
  have e : Uniform2752.Bridge.loss 0 = 39 / 2 ^ 36 + 1 / 2 ^ 80 := rfl
  rw [e]
  push_cast
  norm_num

/-- Any shortage event covered by the failure of the lazy phase has probability at most `loss 0`. -/
theorem short_le_loss
    (short : Orc Alias29.Shortage.Node Alias29.Shortage.Ans (Alias29.Shortage.tr 4) → Prop)
    (covers : ∀ o, short o →
      ¬ Goodn Alias29.Shortage.merkleNodeOf Alias29.Shortage.rsd (Alias29.Shortage.tr 4) o) :
    pr short ≤ ((Uniform2752.Bridge.loss 0 : ℚ) : ℝ) :=
  (pr_mono covers).trans goodn_fits

/-- If the model's layer-0 search returns `none`, the shortage event of the lazy phase happens, or every
offered root input is refused (`failSpace`). -/
theorem owner_none_covered (h : Hash) (c : Ctx) (x : Check 4) (s : x.s = ranks (layer 4))
    (miss : evalWithAnswerFn h (fullUP c (judge 4 x.t) (ftsShape 4) (limit 4)) = none) :
    failSpace 4 x (shp (ftsShape 4)) (orcT h c (ftsShape 4) (limit 4) 0) := by
  obtain ⟨_, hw, hb⟩ := treeFacts (i := 4) (by norm_num) (by norm_num)
  have e : model 4 = ftsShape 4 := by
    unfold model
    rw [if_neg (by norm_num)]
  rw [e] at hw hb
  exact not_found h c 4 x s (ftsShape 4) hw hb miss

#print axioms goodn_fail_tight
#print axioms goodn_fits
#print axioms short_le_loss
#print axioms owner_none_covered
end
end Alias29.Shortage.Keys.Family
