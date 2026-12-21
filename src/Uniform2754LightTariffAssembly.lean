import Uniform2754LightEvalTariff
import Uniform2754LightVDenPos

/-! UNTESTED. The tariff inequality of the digit rows with one shared scale. The scale is the denominator of the
largest active row, `vDen gridUnit q w (q-w.k-w.x) 0`; the price of row `x` is `tariffPrice` at the row's
`E = x%(q+1)` and `L = x/(q+1)`.  Every active row then satisfies the tariff inequality with equality. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse
open scoped Classical
noncomputable section

theorem tariff_scale_price (i : Fin 3) (q : ℕ) (inc fst : Bool) (w : Window) :
    ∃ (scale : ℕ) (price : ℕ → ℕ), 0 < scale ∧
      ∀ x < (q+1)^2, w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q →
        (∑ r ∈ range 5, V_r gridUnit i q inc fst w (x%(q+1)) (x/(q+1)) r) * scale ≤
          price x * vDen gridUnit q w (x%(q+1)) (x/(q+1)) := by
  refine ⟨vDen gridUnit q w (q-w.k-w.x) 0,
    fun x => tariffPrice gridUnit i q inc fst w (x%(q+1)) (x/(q+1)), vDen_pos q w _ _, ?_⟩
  intro x _ hx
  exact le_of_eq (tariffPrice_eq gridUnit i q inc fst w (x%(q+1)) (x/(q+1)) (by omega))

#print axioms tariff_scale_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
