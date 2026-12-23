import Uniform2754LightLargeTickets
import Uniform2754LightTicketBudget

/-! UNTESTED. The large-load storage premise of `valid_ofGrid` from the grid column mass bound:
`grossEnough` turns a column mass plus the wild count below `2^192` into `fitsColumn`. No `sorry`. -/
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


open LeanBridge (binding)

namespace TicketInputs

theorem valid_ofGrid_gross (t : Fin 28) (cuts : Thresholds) (L : Window → ℕ)
    (p : Fin 3 → ℕ → Menu) (Z : Bool → Window → ℕ)
    (first : FirstSource (t.val+1) L) (terminal : TerminalSource (t.val+1) Z)
    (price : ∀ i, TerminalPrice (t.val+1) (p i 0) Z)
    (step : ∀ i, ∀ m < 6, Stage (Event.width i) (7-(m+1)) (t.val+1) (p i (m+1)) (p i m))
    (saved : t.val ≤ 18 → cuts = settingsAt t)
    (flight : 19 ≤ t.val → Reuse.Check grid cuts t)
    (gross : 19 ≤ t.val → ∀ (i : Fin 3) (j : Fin 6), ∀ k ≤ t.val+1,
      let z := binding grid (Event.width i) (t.val+1) (cuts i t).1 (cuts i t).2
      WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible (z.state j.val)) (t.val+1) k
        + z.old j.val k < 2^192) :
    (ofGrid t cuts L p).Valid t cuts Z :=
  valid_ofGrid t cuts L p Z first terminal price step saved flight
    (fun hl i j k hk => Reuse.grossEnough (t.val+1) _ _ k (gross hl i j k hk))

#print axioms valid_ofGrid_gross
end TicketInputs
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
