import Uniform2754LightMixedLoads
import Uniform2754LightCachedInvoice
import Uniform2754ChainPhysicalInvoiceBudget

/-! UNTESTED. The packed route in one statement. Load three uses the explicit result and loads four to
twenty-eight use the packed checks (`mixedLoads`). The conclusion is exactly the hypothesis
`retainedPriceBound` of `Physical.Prices.low`, so it plugs straight into the fee chain.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open PhysicalSum.ChainRim.Temperature (Current)
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

namespace BankLoad

/-- The retained ledger is paid by the warm and terminal prices once the pooled ticket ceiling of the mixed
loads fits beside the grid invoice. -/
theorem packed_route_retained
    {X : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Quote} (p : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Prices X)
    (now : Current) {K : GridInvoice.WidthPolicy} {Y : GridInvoice.Values}
    (good : GridInvoice.Accepted grid K Y) (cuts : Thresholds)
    (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t)
    (depth : ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu)
    (room : GridInvoice.charge grid K Y +
      (FittedLoad.pooledCeiling (mixedLoads cuts depth base) : ℚ) / 10^9 ≤ p.warm + p.terminal) :
    (∑ i : Fin 26, retainedAt i) ≤ p.warm + p.terminal + 123/1000 :=
  FittedLoad.retained_unpacked now good (mixedLoads cuts depth base)
    (fun t _ => mixed_valid cuts depth base t (flight t)) room

#print axioms packed_route_retained

/-- The pooled ticket ceiling of the mixed loads is at most the sum of the per-load caps. Each load supplies an
upper menu `r` agreeing with its bases on the first four columns, the terminal price and stage inequalities for
`r`, 24 row bounds for the bill of `r` and a total. No exact tag maximum is evaluated. -/
theorem mixed_pooled_le_of_upper
    (cuts : Thresholds)
    (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t)
    (depth : ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu)
    (r : Fin 28 → Fin 3 → ℕ → Menu) (rows : Fin 28 → ℕ → ℕ → ℕ) (cap : Fin 28 → ℕ)
    (same : ∀ t : Fin 28, 2 ≤ t.val → ∀ i, ∀ m ≤ 6, ∀ g, ∀ j < 4,
      r t i m g j = (mixedLoads cuts depth base t).base i m g j)
    (last : ∀ t : Fin 28, 2 ≤ t.val → ∀ i,
      TerminalPrice (t.val+1) (r t i 0) (mixedLoads cuts depth base t).last)
    (steps : ∀ t : Fin 28, 2 ≤ t.val → ∀ i, ∀ m < 6,
      Stage (Event.width i) (7-(m+1)) (t.val+1) (r t i (m+1)) (r t i m))
    (checked : ∀ t : Fin 28, 2 ≤ t.val → ∀ b < 8, ∀ i < 3,
      ((TicketInputs.ofGrid t (mixedLoads cuts depth base t).cuts
        (mixedLoads cuts depth base t).first (r t)).bill t b i).2 ≤ rows t b i)
    (totals : ∀ t : Fin 28, 2 ≤ t.val →
      ((List.range 24).map fun j => rows t (j/3) (j%3)).sum ≤ cap t * 10^6) :
    FittedLoad.pooledCeiling (mixedLoads cuts depth base) ≤ ∑ t, cap t := by
  unfold FittedLoad.pooledCeiling
  refine sum_le_sum fun t _ => ?_
  split
  · rename_i lo
    exact FittedLoad.ceiling_of_upper_rows (mixedLoads cuts depth base t) t
      (mixed_valid cuts depth base t (flight t)) (r t) (rows t) (cap t)
      (same t lo) (last t lo) (steps t lo) (checked t lo) (totals t lo)
  · exact Nat.zero_le _

/-- The same bound with the ticket ceilings replaced by one natural cap per load. -/
theorem packed_route_retained_of_upper
    {X : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Quote} (p : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Prices X)
    (now : Current) {K : GridInvoice.WidthPolicy} {Y : GridInvoice.Values}
    (good : GridInvoice.Accepted grid K Y)
    (cuts : Thresholds)
    (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t)
    (depth : ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu)
    (r : Fin 28 → Fin 3 → ℕ → Menu) (rows : Fin 28 → ℕ → ℕ → ℕ) (cap : Fin 28 → ℕ)
    (same : ∀ t : Fin 28, 2 ≤ t.val → ∀ i, ∀ m ≤ 6, ∀ g, ∀ j < 4,
      r t i m g j = (mixedLoads cuts depth base t).base i m g j)
    (last : ∀ t : Fin 28, 2 ≤ t.val → ∀ i,
      TerminalPrice (t.val+1) (r t i 0) (mixedLoads cuts depth base t).last)
    (steps : ∀ t : Fin 28, 2 ≤ t.val → ∀ i, ∀ m < 6,
      Stage (Event.width i) (7-(m+1)) (t.val+1) (r t i (m+1)) (r t i m))
    (checked : ∀ t : Fin 28, 2 ≤ t.val → ∀ b < 8, ∀ i < 3,
      ((TicketInputs.ofGrid t (mixedLoads cuts depth base t).cuts
        (mixedLoads cuts depth base t).first (r t)).bill t b i).2 ≤ rows t b i)
    (totals : ∀ t : Fin 28, 2 ≤ t.val →
      ((List.range 24).map fun j => rows t (j/3) (j%3)).sum ≤ cap t * 10^6)
    (room : GridInvoice.charge grid K Y + ((∑ t, cap t : ℕ) : ℚ) / 10^9 ≤ p.warm + p.terminal) :
    (∑ i : Fin 26, retainedAt i) ≤ p.warm + p.terminal + 123/1000 := by
  have pooled := mixed_pooled_le_of_upper cuts flight depth base r rows cap same last steps checked totals
  refine packed_route_retained p now good cuts flight depth base (le_trans (add_le_add le_rfl ?_) room)
  exact div_le_div_of_nonneg_right (by exact_mod_cast pooled) (by positivity)

#print axioms mixed_pooled_le_of_upper
#print axioms packed_route_retained_of_upper
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
