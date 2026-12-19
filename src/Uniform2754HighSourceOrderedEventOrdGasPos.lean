import Uniform2754HighSourceOrderedEventOrdSliceStep
/-!
Positivity of the one-date gas normalisation (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.

Against Dan's `OrdSliceStep` (`gasWt`, `gasZ`, `gasGam`, `siteAct`, `RunStruct`).

* `gasWt_le_gasZ` : each admissible next slice contributes at most the whole sum: `nxt S' = some l -> gasWt .. S' l <= gasZ ..`.
* `gasWt_empty`   : the empty slice has weight `1`.
* `gasZ_ge_one`   : if the empty slice is admissible (`nxt ∅ = some []`), `1 <= gasZ`.
* `gasGam_ge_one`, `gasGam_pos` : so `Gam_t >= 1 > 0`; the step inequality `Z(S) <= Gam_t * Phi_s(S)` can be divided by `Gam_t`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem gasWt_le_gasZ {u Xi : ℝ} (hu : 0 ≤ u) (hXi : 1 ≤ Xi) {a : Site → ℝ} (ha : ∀ x, 0 ≤ a x)
    (At : Finset (ZMod 2049)) (nxt : RunStruct) {S' : Finset Site} {l : List ℕ} (h : nxt S' = some l) :
    gasWt u Xi a At S' l ≤ gasZ u Xi a At nxt := by
  unfold gasZ
  have hnn : ∀ S'' ∈ (Finset.univ : Finset (Finset Site)), 0 ≤ (match nxt S'' with
      | none => (0 : ℝ)
      | some l => gasWt u Xi a At S'' l) := by
    intro S'' _
    cases hn : nxt S'' with
    | none => simp
    | some l' => simpa using gasWt_nonneg hu hXi ha At S'' l'
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn (Finset.mem_univ S'))
  show gasWt u Xi a At S' l = (match nxt S' with | none => (0 : ℝ) | some l => gasWt u Xi a At S' l)
  simp [h]

theorem gasWt_empty (u Xi : ℝ) (a : Site → ℝ) (At : Finset (ZMod 2049)) : gasWt u Xi a At ∅ [] = 1 := by
  unfold gasWt
  simp [xiW_empty]

theorem gasZ_ge_one {u Xi : ℝ} (hu : 0 ≤ u) (hXi : 1 ≤ Xi) {a : Site → ℝ} (ha : ∀ x, 0 ≤ a x)
    (At : Finset (ZMod 2049)) (nxt : RunStruct) (h : nxt ∅ = some []) : 1 ≤ gasZ u Xi a At nxt := by
  have := gasWt_le_gasZ hu hXi ha At nxt h
  rwa [gasWt_empty] at this

theorem gasGam_ge_one {u Xi kap B : ℝ} (hu : 0 ≤ u) (hXi : 1 ≤ Xi) (hk : 0 ≤ kap) (hB : 0 ≤ B)
    {orph : Site → ℝ} (ho : ∀ x, 0 ≤ orph x) (rootKid : Finset Site) (At : Finset (ZMod 2049))
    (nxt : RunStruct) (h : nxt ∅ = some []) : 1 ≤ gasGam u Xi kap B orph rootKid At nxt :=
  gasZ_ge_one hu hXi (siteAct_nonneg hk hB ho rootKid ∅) At nxt h

theorem gasGam_pos {u Xi kap B : ℝ} (hu : 0 ≤ u) (hXi : 1 ≤ Xi) (hk : 0 ≤ kap) (hB : 0 ≤ B)
    {orph : Site → ℝ} (ho : ∀ x, 0 ≤ orph x) (rootKid : Finset Site) (At : Finset (ZMod 2049))
    (nxt : RunStruct) (h : nxt ∅ = some []) : 0 < gasGam u Xi kap B orph rootKid At nxt :=
  lt_of_lt_of_le one_pos (gasGam_ge_one hu hXi hk hB ho rootKid At nxt h)

#print axioms gasWt_le_gasZ
#print axioms gasWt_empty
#print axioms gasZ_ge_one
#print axioms gasGam_ge_one
#print axioms gasGam_pos
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
