import Uniform2752LargePortExit
import Uniform2752LargePortSpill
import Uniform2752LargePortTotals

/-!
# Large-load assembly from the comparison rows

Only the regular, early, middle, spill and lastTicks fields of the
input Prices matter. Recompute the three weighted rows exactly.
The old total and exit intervals for each of First and Middle remain
inputs, as do the sweep and spill comparisons and the date prices.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
namespace LargePort

/-- Use exact weighted prices until an integer upper bound is needed. -/
def exactPrices (p : Prices) : Prices :=
  { p with
    sw := fun k q => W k q * p.regular k q
    firstTicks := fun k q => W k q * p.early k q
    midTicks := fun k q => W k q * p.middle k q }

structure RowInputs (p : Prices) : Prop where
  sweep : ∀ k i, i ∈ range 98 → live k i → 46 ≤ i+1 →
    W k (i+1) * p.regular k (i+1) ≤ sweepTicks k (i+1)
  first : ∃ old, below old ≤ 390492639 ∧ ExitChange old (exactPrices p).firstTicks
    (4852425043877/10^6) (2676529055882/10^6) (657643661256/10^6)
  middle : ∃ old, below old ≤ 9286386 ∧ ExitChange old (exactPrices p).midTicks
    (106434115835/10^6) (62654442015/10^6) (14320388608/10^6)
  spill : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
    p.spill k (i+1) ≤ middleSpill k (i+1)
  dates : ∀ j ∈ Ico 36 44, below (fun k q => last p k q j) ≤ dateTicks j

theorem arithmetic_of_rows {p : Prices} (h : RowInputs p) : Arithmetic (exactPrices p) := by
  obtain ⟨a,b,c⟩ := sweepCaps (p := (exactPrices p).sw) h.sweep
  obtain ⟨_,fo,fe⟩ := h.first
  obtain ⟨_,mo,me⟩ := h.middle
  exact ⟨fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl,
    a, b, c, firstCap fo fe, middleCap mo me, spillCap p h.spill, finalCap p h.dates⟩

theorem heavy_of_rows {p : Prices} (ph : Physical p) (h : RowInputs p) :
    10^6 * largeBill coreHeavy ≤ 71358/100 :=
  heavy (p := exactPrices p) ⟨ph.sweep, ph.first, ph.mid, ph.finalDate⟩ (arithmetic_of_rows h)

end LargePort
end
end Short2755.Primary.RootGame.Alias29.Reentry
