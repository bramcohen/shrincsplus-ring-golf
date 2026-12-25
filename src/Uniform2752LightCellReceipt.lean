import Uniform2752LightFitWarmPaid
import Uniform2754LightTraceCellPaid

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightCellReceipt` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. The amount premise of the warm paid terminal from the trace sum cases. -/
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

open _root_.Uniform2754.LightNumericBill (traceSum traceSum_cases_le)
open _root_.Uniform2754.LightCost (sumTo)

variable (base : Fin 28 → Fin 3 → ℕ → Menu)

/-- UNTESTED. The `trace` premise of `terminal_of_warm_paid` from the three disjoint `traceSum` cases (`b = 1`, `b > 1` with `k < 10`,
`b > 1` with `10 <= k`), per `k`, with the ceiling `ceil t b i k`. -/
theorem warmTrace_of_cases (h : WarmRest) (ceil : Fin 28 → ℕ → Fin 3 → ℕ → ℕ)
    (initial : ∀ t : Fin 28, ∀ lo : 3 ≤ t.val, ∀ b, 0 < b → b < 8 → ∀ i : Fin 3, ∀ k, k ≤ t.val + 1 → b = 1 →
      traceSum (t.val+1) i k
        (((directFamily base (fittedTiles base warmCuts) (warmRestRows base h) t lo) i k).inputs k) b ≤ ceil t b i k)
    (late : ∀ t : Fin 28, ∀ lo : 3 ≤ t.val, ∀ b, 0 < b → b < 8 → ∀ i : Fin 3, ∀ k, k ≤ t.val + 1 → 1 < b → k < 10 →
      traceSum (t.val+1) i k
        (((directFamily base (fittedTiles base warmCuts) (warmRestRows base h) t lo) i k).inputs k) b ≤ ceil t b i k)
    (tail : ∀ t : Fin 28, ∀ lo : 3 ≤ t.val, ∀ b, 0 < b → b < 8 → ∀ i : Fin 3, ∀ k, k ≤ t.val + 1 → 1 < b → 10 ≤ k →
      traceSum (t.val+1) i k
        (((directFamily base (fittedTiles base warmCuts) (warmRestRows base h) t lo) i k).inputs k) b ≤ ceil t b i k) :
    ∀ t : Fin 28, ∀ lo : 3 ≤ t.val, ∀ b, 0 < b → b < 8 → ∀ i : Fin 3, ∀ k, k ≤ t.val + 1 →
      traceSum (t.val+1) i k
        (((directFamily base (fittedTiles base warmCuts) (warmRestRows base h) t lo) i k).inputs k) b ≤ ceil t b i k :=
  fun t lo b hb hb8 i k hk =>
    traceSum_cases_le (t.val+1) i k _ b (ceil t b i k) (initial t lo b hb hb8 i k hk) (late t lo b hb hb8 i k hk)
      (tail t lo b hb hb8 i k hk) hb

#print axioms warmTrace_of_cases
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
