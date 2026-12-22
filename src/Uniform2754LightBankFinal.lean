import Uniform2754LightMixedLoads
import Uniform2754ChainPhysicalInvoiceBatched

/-! UNTESTED. Each load may choose its own certified bank and depth.
The resulting caps discharge the retained field of the batched invoice. -/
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
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical (batchedTargets)
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

namespace BankLoad

structure BankPlan where
  now : Current
  K : GridInvoice.WidthPolicy
  Y : GridInvoice.Values
  good : GridInvoice.Accepted grid K Y
  base3 : Fin 3 → ℕ → Menu
  A : Fin 28 → BankLoad
  cap : Fin 28 → ℕ
  valid : ∀ t : Fin 28, 3 ≤ t.val → (A t).Valid (t.val+1)
  pos : ∀ t : Fin 28, 3 ≤ t.val → ∀ i, ∀ m ≤ 6, FitMenu.Positive ((A t).bases i m)
  saved : ∀ t : Fin 28, 3 ≤ t.val → t.val ≤ 18 → (A t).cuts = settingsAt t
  flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid (A t).cuts t
  three : ((FittedLoad.three base3).inputs 2).ceiling 2 ≤ cap 2
  bills : ∀ t : Fin 28, 3 ≤ t.val → (((A t).load t).inputs t).ceiling t ≤ cap t
  room : GridInvoice.charge grid K Y + ((∑ t, cap t : ℕ) : ℚ) / 10^9 ≤
    batchedTargets.warm + batchedTargets.terminal

theorem BankPlan.retained (p : BankPlan) :
    (∑ i : Fin 26, retainedAt i) ≤ batchedTargets.warm + batchedTargets.terminal + 123/1000 :=
  retained_of_bank_caps p.now p.good p.base3 p.A p.cap p.valid p.pos p.saved p.flight
    p.three p.bills p.room

end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section

theorem bank_route_batchedFit
    (three : totalCost tripleRows ≤ batchedTargets.three)
    (complete : totalCost otherRows ≤ batchedTargets.complete)
    (incomplete : totalCost gapRows ≤ batchedTargets.gap)
    (late : Edge.late * 10^6 ≤ batchedTargets.late)
    (plan : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.BankLoad.BankPlan)
    (deep : largeBill (during deepRate) ≤ batchedDeep / 10^6) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain :=
  batchedFit ⟨three, complete, incomplete, late, plan.retained⟩ deep

#print axioms bank_route_batchedFit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
