import Uniform2754LightPlanRows
import Uniform2754LightMixedSix

/-! UNTESTED. The row-cap packed plan with its row checks supplied by `mixed_checked_of_six`: load three needs
only the rows b < 6, its neutral stage-six price and neutral bases; the later loads keep the mirror premise.
The base stays a parameter (pass the fitted bases with the `fittedBase%` macro of `LightFittedBase`).
No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)
open PhysicalSum.ChainRim.Temperature (Current)
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

namespace BankLoad

def PackedPlan.ofSix
    {X : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Quote}
    {p : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Prices X}
    (now : Current) (K : GridInvoice.WidthPolicy)
    (cuts : Thresholds) (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t)
    (depth : ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu)
    (rows : Fin 28 → ℕ → ℕ → ℕ) (cap : Fin 28 → ℕ)
    (neutral : ∀ i : Fin 3, ∀ g, ∀ j < 4, base 2 i 0 g j = S)
    (lt : ∀ b < 6, ∀ i < 3,
      (((FittedLoad.three (base 2)).inputs 2).bill 2 b i).2 ≤ rows 2 b i)
    (six : ∀ i : Fin 3,
      leastUnit
        (prefixAmount 3 (((FittedLoad.three (base 2)).inputs 2).ordinary i 5)
          (((FittedLoad.three (base 2)).inputs 2).wild i 5) (threeInterior (Event.width i)),
          2^192 * advanceUnit (Event.width i) 6 3 (H 3)) (billWeight 2 i.val) (stagePair 6)
        ≤ rows 2 6 i.val)
    (later : ∀ t : Fin 28, 3 ≤ t.val → ∀ b < 8, ∀ i < 3,
      ∃ (d : ℕ) (M : BankLoad), packed t d (base t) = M ∧
        (((({ M with cuts := if t.val ≤ 18 then settingsAt t else cuts } : BankLoad).load t).inputs t).bill t b i).2 ≤
          rows t b i)
    (totals : ∀ t : Fin 28, 2 ≤ t.val →
      ((List.range 24).map fun j => rows t (j/3) (j%3)).sum ≤ cap t * 10^6)
    (room : GridInvoice.charge grid K gridValues + ((∑ t, cap t : ℕ) : ℚ) / 10^9 ≤ p.warm + p.terminal) :
    PackedPlan p :=
  PackedPlan.ofRows now K cuts flight depth base rows cap
    (mixed_checked_of_six cuts depth base rows neutral lt six later) totals room

#print axioms PackedPlan.ofSix
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
