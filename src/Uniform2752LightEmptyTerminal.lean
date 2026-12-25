import Uniform2752LightCachedReceipts
import Uniform2752LightSavedEmpty
import Uniform2752LightSweepCheck
import Uniform2752LightLoadReceipts

/-! UNTESTED (never built; no toolchain). Self-contained, allowance-parametric port of the 2,753 module `Uniform2754LightEmptyTerminal`: the allowance is the argument `A`; the allowance-free defs are copied here from the original instead of imported. Original note: UNTESTED. `terminal_of_cached_receipts` with no retained tag values, no saved strip totals, and the late rows built
from one sweep per width and load. The remaining inputs are the base menus, the cuts, the three-load menus `p`, the
sweeps of loads `t >= 19`, and the per-load receipt ceilings with their one aggregate check. -/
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
open _root_.Uniform2754.LightNumericBill (receiptCheckAt receipt testSaved no_saved sweepAux)
open _root_.Uniform2754.LightRootRead (pairedPacked)

variable (base : Fin 28 → Fin 3 → ℕ → Menu) (cuts : Fin 28 → Thresholds)

theorem terminal_of_empty_caches_at (A : ℕ) (p : Fin 3 → ℕ → Menu)
    (sweeps : ∀ t : Fin 28, 19 ≤ t.val → ∀ i,
      sweepAux (traceSetup t (cuts t) i) 6 0 ((traceSetup t (cuts t) i).state 0) = true)
    (caps : ℕ → ℕ)
    (first : receipt pairedPacked 3 (initialPayload p) ≤ caps 3)
    (later : ∀ t : Fin 28, 3 ≤ t.val →
      receipt pairedPacked (t.val+1)
        (cachedPayload base cuts emptyCache
          (lateOfSweeps (data := cachedTiles base cuts emptyCache) sweeps)
          (fun _ _ _ _ => none) t) ≤ caps (t.val+1))
    (room : receiptCheckAt (A := A) caps = true) :
    ∃ c : Fin 28 → ℕ,
      dutyPrice (naturalDeck gridUnit) ≤ ((∑ t, c t : ℕ) : ℚ) / 10^9 ∧
      (∑ t, c t) ≤ A :=
  terminal_of_cached_receipts_at (A := A) base cuts emptyCache
    (lateOfSweeps (data := cachedTiles base cuts emptyCache) sweeps)
    (fun _ => fun _ _ _ => none) p (savedPrices_empty base cuts)
    (fun t _ i k _ => no_saved (t.val+1) i k _) caps first later room

#print axioms terminal_of_empty_caches_at
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

