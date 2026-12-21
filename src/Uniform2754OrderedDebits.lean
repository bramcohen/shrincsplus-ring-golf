import Uniform2754OrderedSkipRounding
import Uniform2754OrderedRounding
import Uniform2754OrderedEarlyPins
import Uniform2754OrderedProgramReserve

namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Batch

/-- Independent continuation from position 36, averaging the distinguished
ticket and allowing mass 1/2048 at each initial site for each helper. -/
def LastEight : Prop :=
  ∀ x ∈ EndTable.reserveCells, rowWeight x ≠ 0 →
    avg (terminalRate (suffix36 (n:=x.2.2) (width x))) ≤ 1/2^25

theorem overflow_paid (proj : Selector) (h : LastEight) : PhysicalBound proj :=
  physical_of_early proj fun x hx hw => terminal_of_last_eight (width x) (h x hx hw)

variable (proj : Selector) (dropped : Omission)

def Omitted : Prop :=
  ∀ x ∈ EndTable.reserveCells, rowWeight x ≠ 0 → SkipCover proj dropped x

theorem omission_paid (h : Omitted proj dropped) : SkipBound proj dropped :=
  skip_of_cover proj dropped skip_rounding h

theorem reserves (ht : LastEight) (ho : Omitted proj dropped) :
    increase proj dropped * 2^20 + (∑ x ∈ EndTable.reserveCells, ticks x 2) ≤ 1886773 :=
  budget proj dropped (overflow_paid proj ht) (omission_paid proj dropped ho)

theorem ordered (fallback : Fin 3 → ℕ → ℕ → ℕ → ℚ)
    (hm : ShortMenu proj) (hr : RetainedBound proj dropped fallback)
    (ht : LastEight) (ho : Omitted proj dropped) :
    (∑ x ∈ EndTable.reserveCells, (bill proj x Link.physCost + ticks x 2)) ≤
      (∑ x ∈ EndTable.reserveCells, retainedTicks proj x) + 1886773 :=
  aggregate proj dropped fallback hm hr (overflow_paid proj ht) (omission_paid proj dropped ho)

theorem program (G : Fin 3 → ℕ → ℕ) (p pF : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (last lastF : Fin 3 → ℕ → ℕ → ℚ) (ht : LastEight) (ho : Omitted proj dropped) :
    programFine G (augmented proj dropped p) (augmented proj dropped pF) last lastF +
        (∑ x ∈ EndTable.reserveCells, ticks x 2) / 2^20 ≤
      programFine G p pF last lastF + 1886773 / 2^20 :=
  program_budget proj dropped G p pF last lastF (overflow_paid proj ht) (omission_paid proj dropped ho)

#print axioms ordered
#print axioms program
end
end Uniform2754.PriceBridge.OrderedReserve
