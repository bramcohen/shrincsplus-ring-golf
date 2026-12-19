import Uniform2754HighSourceOrderedEventOrdSliceStep
/-!
Monotonicity of the one-date gas in the activities (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Imports Dan's `OrdSliceStep` only.

* `gasWt_mono` : `0 <= a x <= a' x` for all `x` gives `gasWt .. a .. <= gasWt .. a' ..` (`u, Xi >= 0`, in fact `0 <= u`, `1 <= Xi`).
* `gasZ_mono`  : the same for the sum `gasZ`.
* `siteAct_mono_kids` : `kids S ⊆ kids T` gives `siteAct .. S x <= siteAct .. T x` (for `0 <= kap`).
* `gasZ_mono_kids`    : so `gasZ` over the activities of `S` is at most that of `T` when `kids S ⊆ kids T`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem gasWt_mono {u Xi : ℝ} (hu : 0 ≤ u) (hXi : 1 ≤ Xi) {a a' : Site → ℝ} (ha : ∀ x, 0 ≤ a x)
    (haa : ∀ x, a x ≤ a' x) (At : Finset (ZMod 2049)) (S' : Finset Site) (l : List ℕ) :
    gasWt u Xi a At S' l ≤ gasWt u Xi a' At S' l := by
  unfold gasWt
  have hx : 0 ≤ xiW Xi S' At := zero_le_one.trans (one_le_xiW hXi S' At)
  have hprod : ∏ x ∈ S', a x ≤ ∏ x ∈ S', a' x :=
    Finset.prod_le_prod (fun x _ => ha x) (fun x _ => haa x)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hprod (pow_nonneg hu _)) hx

theorem gasZ_mono {u Xi : ℝ} (hu : 0 ≤ u) (hXi : 1 ≤ Xi) {a a' : Site → ℝ} (ha : ∀ x, 0 ≤ a x)
    (haa : ∀ x, a x ≤ a' x) (At : Finset (ZMod 2049)) (nxt : RunStruct) :
    gasZ u Xi a At nxt ≤ gasZ u Xi a' At nxt := by
  unfold gasZ
  refine Finset.sum_le_sum fun S' _ => ?_
  cases nxt S' with
  | none => simp
  | some l => simpa using gasWt_mono hu hXi ha haa At S' l

theorem siteAct_mono_kids {kap B : ℝ} (hk : 0 ≤ kap) (orph : Site → ℝ) (rootKid : Finset Site)
    {S T : Finset Site} (h : kids S ⊆ kids T) (x : Site) :
    siteAct kap B orph rootKid S x ≤ siteAct kap B orph rootKid T x := by
  unfold siteAct
  by_cases hx : x ∈ kids S
  · have hxT : x ∈ kids T := h hx
    simp [hx, hxT]
  · by_cases hxT : x ∈ kids T
    · simp [hx, hxT, hk]
    · simp [hx, hxT]

theorem gasZ_mono_kids {u Xi kap B : ℝ} (hu : 0 ≤ u) (hXi : 1 ≤ Xi) (hk : 0 ≤ kap) (hB : 0 ≤ B)
    {orph : Site → ℝ} (ho : ∀ x, 0 ≤ orph x) (rootKid : Finset Site) (At : Finset (ZMod 2049))
    (nxt : RunStruct) {S T : Finset Site} (h : kids S ⊆ kids T) :
    gasZ u Xi (siteAct kap B orph rootKid S) At nxt ≤ gasZ u Xi (siteAct kap B orph rootKid T) At nxt :=
  gasZ_mono hu hXi (siteAct_nonneg hk hB ho rootKid S) (siteAct_mono_kids hk orph rootKid h) At nxt

#print axioms gasWt_mono
#print axioms gasZ_mono
#print axioms siteAct_mono_kids
#print axioms gasZ_mono_kids
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
