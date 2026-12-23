import Uniform2754LightPlanBills
import Uniform2754LightMixedLoads

/-! UNTESTED. `PackedPlan.ofBills` with its per-load totals supplied by `mixed_totals_of_mirrors`: load three
by its own total (`TicketInputs.total` unfolds to the list sum of the 24 bills), the later loads through
evaluable mirrors at independent split depths. The base stays a parameter (pass `fittedBase%`).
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
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

namespace BankLoad

def PackedPlan.ofMirrors
    {X : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Quote}
    {p : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Prices X}
    (now : Current) (K : GridInvoice.WidthPolicy)
    (cuts : Thresholds) (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t)
    (depth : ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu) (cap : Fin 28 → ℕ)
    (three : ((FittedLoad.three (base 2)).inputs 2).total 2 ≤ cap 2 * 10^6)
    (later : ∀ t : Fin 28, 3 ≤ t.val →
      ∃ (d : ℕ → ℕ) (M : ℕ → BankLoad),
        (∀ j < 24, packed t (d j) (base t) = M j) ∧
        ((List.range 24).map fun j =>
          let A := { (M j) with cuts := if t.val ≤ 18 then settingsAt t else cuts }
          (((A.load t).inputs t).bill t (j/3) (j%3)).2).sum ≤ cap t * 10^6)
    (room : GridInvoice.charge grid K gridValues + ((∑ t, cap t : ℕ) : ℚ) / 10^9 ≤ p.warm + p.terminal) :
    PackedPlan p :=
  PackedPlan.ofBills now K cuts flight depth base cap
    (fun t lo => mixed_totals_of_mirrors cuts depth base cap three later t lo) room

#print axioms PackedPlan.ofMirrors
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
