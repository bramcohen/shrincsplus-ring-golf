import Uniform2754LightDigitWire

/-! UNTESTED. The dot inequality of the digit rows as a numeric loop.  `dotLoop` is the sum over the `(q+1)^2` rows
of the packed arrival digit times the tariff price, computed with the plain `sumTo` loop (no `Finset` sum, no
`Classical` filter); `dotLoop_eq` identifies it with the sum of `digitRows_of_dot`.  `terminalSource_of_loop` and
`firstSource_of_loop` then ask only for the integer comparison `2^144 * dotLoop <= limit * vDen ...` for each window,
which is a closed natural-number check.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open scoped Classical
noncomputable section

def dotLoop (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) : ℕ :=
  _root_.Uniform2754.LightCost.sumTo (fun x =>
    if w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q then
      digitArrival i q w x * tariffPrice gridUnit i q h j w (x%(q+1)) (x/(q+1)) else 0) ((q+1)^2)

theorem dotLoop_eq (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) :
    dotLoop i q h j w = ∑ x ∈ range ((q+1)^2),
      if w.k+w.x+(x%(q+1))+(x/(q+1)) ≤ q then
        digitArrival i q w x * tariffPrice gridUnit i q h j w (x%(q+1)) (x/(q+1)) else 0 :=
  lightSumTo_eq _ _

theorem terminalSource_of_loop (q : ℕ) (L : Bool → Window → ℕ)
    (loop : ∀ i h w, domain q w →
      2^144 * dotLoop i q h false w ≤ (L h w / 3999) * vDen gridUnit q w (q-w.k-w.x) 0) :
    TerminalSource q L :=
  terminalSource_of_dot q L fun i h w hw => by rw [← dotLoop_eq]; exact loop i h w hw

theorem firstSource_of_loop (q : ℕ) (L : Window → ℕ)
    (loop : ∀ i w, domain q w →
      2^144 * dotLoop i q false true w ≤ L w * vDen gridUnit q w (q-w.k-w.x) 0) :
    FirstSource q L :=
  firstSource_of_dot q L fun i w hw => by rw [← dotLoop_eq]; exact loop i w hw

#print axioms terminalSource_of_loop
#print axioms firstSource_of_loop
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
