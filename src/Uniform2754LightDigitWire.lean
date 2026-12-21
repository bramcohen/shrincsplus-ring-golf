import Uniform2754LightDigitRows
import Uniform2754LightTariffAssembly

/-! UNTESTED. `DigitRows` from one integer dot inequality.  The scale is the denominator of the largest active row
and the price of row `x` is `tariffPrice` at that row (`tariffPrice_eq`); the tariff half of `DigitRows` is then
discharged for every window and every flag pair, so the only premise left for the b7 terminal and first sources is
the dot inequality below, a finite integer comparison of the packed arrival digits against the stated limit.  No
`sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open scoped Classical
noncomputable section

theorem digitRows_of_dot (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) (limit : ℕ)
    (dot : 2^144 * (∑ x ∈ range ((q+1)^2),
      if w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q then
        digitArrival i q w x * tariffPrice gridUnit i q h j w (x%(q+1)) (x/(q+1)) else 0)
      ≤ limit * vDen gridUnit q w (q-w.k-w.x) 0) :
    DigitRows i q h j w limit := by
  refine ⟨vDen gridUnit q w (q-w.k-w.x) 0,
    fun x => tariffPrice gridUnit i q h j w (x%(q+1)) (x/(q+1)), vDen_pos q w _ _, ?_, dot⟩
  intro x _ hx
  exact le_of_eq (tariffPrice_eq gridUnit i q h j w (x%(q+1)) (x/(q+1)) (by omega))

theorem terminalSource_of_dot (q : ℕ) (L : Bool → Window → ℕ)
    (dot : ∀ i h w, domain q w →
      2^144 * (∑ x ∈ range ((q+1)^2),
        if w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q then
          digitArrival i q w x * tariffPrice gridUnit i q h false w (x%(q+1)) (x/(q+1)) else 0)
        ≤ (L h w / 3999) * vDen gridUnit q w (q-w.k-w.x) 0) :
    TerminalSource q L :=
  terminalSource_of_digitRows q L fun i h w hw => digitRows_of_dot i q h false w _ (dot i h w hw)

theorem firstSource_of_dot (q : ℕ) (L : Window → ℕ)
    (dot : ∀ i w, domain q w →
      2^144 * (∑ x ∈ range ((q+1)^2),
        if w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q then
          digitArrival i q w x * tariffPrice gridUnit i q false true w (x%(q+1)) (x/(q+1)) else 0)
        ≤ L w * vDen gridUnit q w (q-w.k-w.x) 0) :
    FirstSource q L :=
  firstSource_of_digitRows q L fun i w hw => digitRows_of_dot i q false true w _ (dot i w hw)

#print axioms terminalSource_of_dot
#print axioms firstSource_of_dot
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
