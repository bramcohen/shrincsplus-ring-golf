import Uniform2754HighSourceOrderedEventOrdSlicePot
import Mathlib.Tactic.Linarith
/-!
The one-date step of the K = 0 run-gas supersolution, as a statement (danieljperry-c1).  DRAFT, UNTESTED upstream
(type-checked only against a local stub of the imported definitions).  No `sorry`.  Additive, new names.

Against Amine's `slicePot`, `xiW`, `listPot` (OrdSlicePot, OrdXiInd, OrdRunPot) and `kids`, `Meet`.

* `siteAct kap B orph rootKid S x` : the activity of site `x` at the next date: `orph x * B * kap`, plus `kap` at a root kid,
  plus `kap` if `x ∈ kids S`.
* `gasWt`, `gasZ`     : weight of one next slice (`u` per run, product of activities, `Xi` once if it meets `At`) and the sum over
  all admissible next slices, the admissible slices and their run lengths given by a `RunStruct`.
* `gasGam`            : `Gam_t = gasZ` of the empty current slice.
* `SliceStep`         : the proposition `Z_t(S) <= Gam_t * slicePot Lam kaps Xi S As l` for every admissible current slice.
* `siteAct_nonneg`, `gasWt_nonneg`, `gasZ_nonneg`, `sliceStep_empty`.

The proof of `SliceStep` for the certified `kap` table is the K = 0 accounting with `Zrun_block_le` (OrdRunGas3) and `Z3_le`
(OrdRunGas2), after the cycle-to-list bridge; it is not in this file.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- The site activity at the next date `t`, for the current slice `S`:
orphan density times `B` times `kap_t`, plus `kap_t` at a root kid, plus `kap_t` if the site is a kid of `S`
(Amine's `a_x = base_x + kap_t [x kid of S]`, 203038Z). -/
def siteAct (kap B : ℝ) (orph : Site → ℝ) (rootKid S : Finset Site) (x : Site) : ℝ :=
  orph x * B * kap + (if x ∈ rootKid then kap else 0) + (if x ∈ kids S then kap else 0)

/-- Gas weight of one next slice `S'` with run-length list `l`: `u` per run, the activity at each site, and `Xi` once if `S'` meets `At`. -/
def gasWt (u Xi : ℝ) (a : Site → ℝ) (At : Finset (ZMod 2049)) (S' : Finset Site) (l : List ℕ) : ℝ :=
  u ^ l.length * (∏ x ∈ S', a x) * xiW Xi S' At

/-- The run structure of a slice: `some l` (the cyclic list of run lengths) when the set is an admissible slice, `none` otherwise.
For the next slice the admissible sets are the unions of runs of length at least `2` separated by at least one empty site. -/
abbrev RunStruct := Finset Site → Option (List ℕ)

/-- Partition function of the next-slice gas: the sum of `gasWt` over all admissible next slices. -/
def gasZ (u Xi : ℝ) (a : Site → ℝ) (At : Finset (ZMod 2049)) (nxt : RunStruct) : ℝ :=
  ∑ S' : Finset Site, match nxt S' with
    | none => 0
    | some l => gasWt u Xi a At S' l

/-- `Gam_t`: the partition function of the empty current slice (kids of `∅` are empty, only the base activities). -/
def gasGam (u Xi kap B : ℝ) (orph : Site → ℝ) (rootKid : Finset Site) (At : Finset (ZMod 2049)) (nxt : RunStruct) : ℝ :=
  gasZ u Xi (siteAct kap B orph rootKid ∅) At nxt

/-- THE ONE-DATE STEP (K = 0 form), as a proposition.  For every admissible current slice `S` with run lengths `l`,
`Z_t(S) <= Gam_t * Phi_s(S)`, where `Phi_s(S) = slicePot Lam kaps Xi S As l` is Amine's slice potential at date `s`
(`Xi` once if `S` meets `As`, `Lam * kaps ^ n` per run) and `Z_t(S)` is the gas over next slices with the activities of `siteAct`.
Here `As`, `At` are the root-facing windows `window (r_s + 1023) 4`, `window (r_t + 1023) 4`, `cur` and `nxt` the run structures
of the current and the next date (for `cur`, runs of any length at least `1`).  Equivalent to Amine's `R = Z(S) / (Z(∅) Phi_s(S)) <= 1`. -/
def SliceStep (Lam kaps kapt Xi u B : ℝ) (As At : Finset (ZMod 2049)) (orph : Site → ℝ) (rootKid : Finset Site)
    (cur nxt : RunStruct) : Prop :=
  ∀ (S : Finset Site) (l : List ℕ), cur S = some l →
    gasZ u Xi (siteAct kapt B orph rootKid S) At nxt ≤
      gasGam u Xi kapt B orph rootKid At nxt * slicePot Lam kaps Xi S As l

theorem siteAct_nonneg {kap B : ℝ} (hk : 0 ≤ kap) (hB : 0 ≤ B) {orph : Site → ℝ} (ho : ∀ x, 0 ≤ orph x)
    (rootKid S : Finset Site) (x : Site) : 0 ≤ siteAct kap B orph rootKid S x := by
  unfold siteAct
  have h1 : 0 ≤ orph x * B * kap := mul_nonneg (mul_nonneg (ho x) hB) hk
  split_ifs <;> linarith

theorem gasWt_nonneg {u Xi : ℝ} (hu : 0 ≤ u) (hXi : 1 ≤ Xi) {a : Site → ℝ} (ha : ∀ x, 0 ≤ a x)
    (At : Finset (ZMod 2049)) (S' : Finset Site) (l : List ℕ) : 0 ≤ gasWt u Xi a At S' l := by
  unfold gasWt
  exact mul_nonneg (mul_nonneg (pow_nonneg hu _) (Finset.prod_nonneg fun x _ => ha x))
    (zero_le_one.trans (one_le_xiW hXi S' At))

theorem gasZ_nonneg {u Xi : ℝ} (hu : 0 ≤ u) (hXi : 1 ≤ Xi) {a : Site → ℝ} (ha : ∀ x, 0 ≤ a x)
    (At : Finset (ZMod 2049)) (nxt : RunStruct) : 0 ≤ gasZ u Xi a At nxt := by
  unfold gasZ
  refine Finset.sum_nonneg fun S' _ => ?_
  cases nxt S' with
  | none => simp
  | some l => simpa using gasWt_nonneg hu hXi ha At S' l

/-- The empty current slice satisfies the step trivially (`Phi_s(∅) = 1` with no runs). -/
theorem sliceStep_empty (Lam kaps kapt Xi u B : ℝ) (As At : Finset (ZMod 2049)) (orph : Site → ℝ)
    (rootKid : Finset Site) (cur nxt : RunStruct) (_h : cur ∅ = some []) :
    gasZ u Xi (siteAct kapt B orph rootKid ∅) At nxt ≤
      gasGam u Xi kapt B orph rootKid At nxt * slicePot Lam kaps Xi ∅ As [] := by
  rw [slicePot_empty, mul_one]
  exact le_rfl

#print axioms siteAct_nonneg
#print axioms gasZ_nonneg
#print axioms sliceStep_empty
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
