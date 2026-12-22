import Uniform2754LightWarmCuts
import Uniform2754LightClipFlight
import Uniform2754LightComputedFlights

/-! UNTESTED. Use the published width basis for all nine late loads. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad


open _root_.Uniform2754.LightNumericBill (receiptCheck)

def WarmPass : Prop :=
  ∀ t : Fin 28, 19 ≤ t.val → ∀ i : Fin 3,
    reducedFlight (traceSetup t (warmCuts t) i) = true

variable (base : Fin 28 → Fin 3 → ℕ → Menu)

def warmRows (h : WarmPass) : LateRows (fittedTiles base warmCuts) :=
  lateRowsOfChecks base warmCuts (fun t ht => check_of_reduced t (warmCuts t) (h t ht))

theorem terminal_of_warm (p : Fin 3 → ℕ → Menu) (h : WarmPass)
    (room : receiptCheck (computedReceipt base warmCuts (warmRows base h) p) = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ 117578906000 :=
  terminal_of_flights base warmCuts p
    (fun t ht => check_of_reduced t (warmCuts t) (h t ht)) room

#print axioms terminal_of_warm
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
