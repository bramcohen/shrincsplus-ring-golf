import Uniform2752LightWarmLocalRows
import Uniform2752LightFitRootIndep

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightFitWarmRoot` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. The root premise of the warm local rows from the root fields alone. -/
set_option autoImplicit false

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


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward.RoundedRates.Direct.Inverse.LeanBridge (binding)
open FittedLoad (Arrivals)
open _root_.Uniform2754.LightNumericBill (JointStrip TraceRows Strips)

open _root_.Uniform2754.LightNumericBill (Payload rootFields)

variable (base : Fin 28 → Fin 3 → ℕ → Menu)

/-- UNTESTED. The `hroot` premise of `terminal_of_local_rows`: for later loads it reduces to `rootFields` of `rawFields (base t)` and the hits of
`fittedTiles base warmCuts t` alone, whatever the late rows (so no `WarmRest` premise enters the certificates); load three keeps its own premise. -/
theorem warmRoot_of_fields (p : Fin 3 → ℕ → Menu) (h : WarmRest) (loc : Fin 28 → ℕ → Fin 3 → Payload)
    (third : ∀ t : Fin 28, t.val = 2 → ∀ i : Fin 3, ∀ n, n < 36 →
      receiptFields base warmCuts (warmRestRows base h) p t i n = loc t 0 i i n)
    (later : ∀ t : Fin 28, 3 ≤ t.val → ∀ i : Fin 3, ∀ n, n < 36 →
      rootFields (rawFields (base t)) (fittedTiles base warmCuts t).hits i n = loc t 0 i i n) :
    ∀ t : Fin 28, 2 ≤ t.val → ∀ i : Fin 3, ∀ n, n < 36 →
      receiptFields base warmCuts (warmRestRows base h) p t i n = loc t 0 i i n := by
  intro t ht i n hn
  by_cases h2 : t.val = 2
  · exact third t h2 i n hn
  · rw [receiptFields_root base warmCuts (warmRestRows base h) p t (by omega) i n hn]
    exact later t (by omega) i n hn

#print axioms warmRoot_of_fields
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
