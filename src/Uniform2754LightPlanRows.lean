import Uniform2754LightGridPlan

/-! UNTESTED. A packed plan from per-load row caps.
`PackedPlan.ofRows` is `PackedPlan.ofGrid` with the pooled ceiling replaced by small integer data: for the loads
`mixedLoads cuts depth base t` (t >= 2) each of the 24 bill rows is bounded by `rows t b i` directly (as in
`pooledCeiling_le_of_rows`), the 24 rows total at most `cap t * 10^6`, and the grid charge plus the sum of the
caps fits the warm and terminal allowance. It still carries `now : Current`, the flight premise and the base
menus. No `sorry`. -/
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
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

namespace BankLoad

def PackedPlan.ofRows
    {X : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Quote}
    {p : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Prices X}
    (now : Current) (K : GridInvoice.WidthPolicy)
    (cuts : Thresholds) (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t)
    (depth : ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu)
    (rows : Fin 28 → ℕ → ℕ → ℕ) (cap : Fin 28 → ℕ)
    (checked : ∀ t : Fin 28, 2 ≤ t.val → ∀ b < 8, ∀ i < 3,
      (((mixedLoads cuts depth base t).inputs t).bill t b i).2 ≤ rows t b i)
    (totals : ∀ t : Fin 28, 2 ≤ t.val →
      ((List.range 24).map fun j => rows t (j/3) (j%3)).sum ≤ cap t * 10^6)
    (room : GridInvoice.charge grid K gridValues + ((∑ t, cap t : ℕ) : ℚ) / 10^9 ≤ p.warm + p.terminal) :
    PackedPlan p :=
  PackedPlan.ofGrid now K cuts flight depth base
    (le_trans
      (add_le_add le_rfl
        (div_le_div_of_nonneg_right
          (by exact_mod_cast pooledCeiling_le_of_rows (mixedLoads cuts depth base) rows cap checked totals)
          (by positivity)))
      room)

#print axioms PackedPlan.ofRows
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
