import Uniform2754HighSourceOrderedEventOrdSliceStep
/-!
`SliceStep` from an upper bound on `Z(S)` and a lower bound on `Gam_t` (amine).  DRAFT, UNTESTED (not built).  No `sorry`.
Additive, new names.  Imports Dan's `OrdSliceStep` only.

The product-form route: for each admissible current slice `S` find `U` (an upper bound on `gasZ` of `S`, e.g. the three-state cut bound)
and `L` (a lower bound on `gasGam`, e.g. the forced-empty product of `Z3_split_ge`) with `U <= L * Phi_s(S)`.

* `step_of_bounds`         : the real-number inequality chain `Z <= U`, `L <= G`, `U <= L * Phi`, `0 <= Phi` give `Z <= G * Phi`.
* `step_of_bracket`        : the same with a bracket `c`: `Z <= c * Zp`, `Zp <= Lp`... i.e. `U = c * V`, `V * c <= L * Phi` is not needed; the
  statement is `Z <= c * V`, `L <= G`, `c * V <= L * Phi`.  (Kept separate so the loss factor `c` is explicit.)
* `sliceStep_of_bounds`    : `SliceStep` follows from the existence, for every admissible `S`, of `U` and `L` as above.
* `sliceStep_of_product_bounds` : the version where `U` and `L` are given as functions of `S` and `l`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem step_of_bounds {Z G Phi U L : ℝ} (hZ : Z ≤ U) (hL : L ≤ G) (hU : U ≤ L * Phi) (hPhi : 0 ≤ Phi) :
    Z ≤ G * Phi :=
  hZ.trans (hU.trans (mul_le_mul_of_nonneg_right hL hPhi))

theorem step_of_bracket {Z G Phi V L c : ℝ} (hZ : Z ≤ c * V) (hL : L ≤ G) (hU : c * V ≤ L * Phi) (hPhi : 0 ≤ Phi) :
    Z ≤ G * Phi :=
  step_of_bounds hZ hL hU hPhi

theorem sliceStep_of_bounds (Lam kaps kapt Xi u B : ℝ) (As At : Finset (ZMod 2049)) (orph : Site → ℝ)
    (rootKid : Finset Site) (cur nxt : RunStruct)
    (hPhi : ∀ (S : Finset Site) (l : List ℕ), cur S = some l → 0 ≤ slicePot Lam kaps Xi S As l)
    (h : ∀ (S : Finset Site) (l : List ℕ), cur S = some l → ∃ U L : ℝ,
      gasZ u Xi (siteAct kapt B orph rootKid S) At nxt ≤ U ∧
      L ≤ gasGam u Xi kapt B orph rootKid At nxt ∧
      U ≤ L * slicePot Lam kaps Xi S As l) :
    SliceStep Lam kaps kapt Xi u B As At orph rootKid cur nxt := by
  intro S l hS
  obtain ⟨U, L, h1, h2, h3⟩ := h S l hS
  exact step_of_bounds h1 h2 h3 (hPhi S l hS)

theorem sliceStep_of_product_bounds (Lam kaps kapt Xi u B : ℝ) (As At : Finset (ZMod 2049)) (orph : Site → ℝ)
    (rootKid : Finset Site) (cur nxt : RunStruct)
    (hPhi : ∀ (S : Finset Site) (l : List ℕ), cur S = some l → 0 ≤ slicePot Lam kaps Xi S As l)
    (Up Lo : Finset Site → List ℕ → ℝ)
    (h1 : ∀ S l, cur S = some l → gasZ u Xi (siteAct kapt B orph rootKid S) At nxt ≤ Up S l)
    (h2 : ∀ S l, cur S = some l → Lo S l ≤ gasGam u Xi kapt B orph rootKid At nxt)
    (h3 : ∀ S l, cur S = some l → Up S l ≤ Lo S l * slicePot Lam kaps Xi S As l) :
    SliceStep Lam kaps kapt Xi u B As At orph rootKid cur nxt :=
  sliceStep_of_bounds Lam kaps kapt Xi u B As At orph rootKid cur nxt hPhi
    (fun S l hS => ⟨Up S l, Lo S l, h1 S l hS, h2 S l hS, h3 S l hS⟩)

#print axioms step_of_bounds
#print axioms step_of_bracket
#print axioms sliceStep_of_bounds
#print axioms sliceStep_of_product_bounds
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
