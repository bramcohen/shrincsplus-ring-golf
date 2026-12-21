import Uniform2754LightDigitDot
import Uniform2754LightDigitWire

/-! UNTESTED. Terminal and first sources from the packed digit check of `of_packed_digit`, with the shared scale
`vDen gridUnit q w (q-w.k-w.x) 0` and the row prices `tariffPrice`.  The tariff premise of `of_packed_digit` is
`tariffPrice_eq`, the scale is positive by `vDen_pos`; what remains per window is the radix `R`, the price cap `C`, the
two cap facts `hp` and `big`, and the single packed comparison `check`.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open scoped Classical
noncomputable section
namespace Sources
open _root_.Uniform2754.LightDigitDot _root_.Alias29.Radix

/-- The packed check for one window and flag pair, stated on the shared scale and the tariff prices. -/
def PackedCheck (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) (limit : ℕ) : Prop :=
  ∃ R C : ℕ,
    (∀ x < (q+1)^2, tariffPrice gridUnit i q h j w (x%(q+1)) (x/(q+1)) ≤ C) ∧
    (∑ x ∈ range ((q+1)^2), digitLane i q w x) * C < R ∧
    2^144 * _root_.Alias29.Radix.unpack R
      (_root_.Alias29.Radix.encode R ((q+1)^2) (digitLane i q w) *
        _root_.Alias29.Radix.encode R ((q+1)^2)
          (revPrice ((q+1)^2) (fun x => tariffPrice gridUnit i q h j w (x%(q+1)) (x/(q+1)))))
      ((q+1)^2 - 1) ≤ limit * vDen gridUnit q w (q-w.k-w.x) 0

theorem digitRows_of_packed {i : Fin 3} {q : ℕ} {h j : Bool} {w : Window} {limit : ℕ}
    (hc : PackedCheck i q h j w limit) : DigitRows i q h j w limit := by
  obtain ⟨R, C, hp, big, check⟩ := hc
  refine of_packed_digit R (vDen gridUnit q w (q-w.k-w.x) 0) C
    (fun x => tariffPrice gridUnit i q h j w (x%(q+1)) (x/(q+1))) (vDen_pos q w _ _) ?_ hp big check
  intro x _ hx
  exact le_of_eq (tariffPrice_eq gridUnit i q h j w (x%(q+1)) (x/(q+1)) hx)

theorem terminalSource_of_packed (q : ℕ) (L : Bool → Window → ℕ)
    (rows : ∀ i h w, domain q w → PackedCheck i q h false w (L h w / 3999)) :
    TerminalSource q L :=
  terminalSource_of_digitRows q L fun i h w hw => digitRows_of_packed (rows i h w hw)

theorem firstSource_of_packed (q : ℕ) (L : Window → ℕ)
    (rows : ∀ i w, domain q w → PackedCheck i q false true w (L w)) :
    FirstSource q L :=
  firstSource_of_digitRows q L fun i w hw => digitRows_of_packed (rows i w hw)

#print axioms terminalSource_of_packed
#print axioms firstSource_of_packed
end Sources
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
