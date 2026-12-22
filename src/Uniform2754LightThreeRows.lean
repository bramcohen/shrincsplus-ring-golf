import Uniform2754LightSmallRows
import Uniform2754LightTraceAmounts
import Uniform2754LightFittedThree

/-! UNTESTED. Load three: the cuts of `FittedLoad.three bases` are `settingsAt 2` (its `saved` field), so `smallRows 2` gives
`threeRows : forall i, TraceRows (traceSetup 2 (three sixBase).cuts i)`. With it `traceAmount_eq` is the `six` premise of
`terminal_of_strips` at load three: `six_three`. No `sorry`. -/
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
open _root_.Uniform2754.LightNumericBill (TraceRows)

theorem three_cuts (bases : Fin 3 → ℕ → Menu) :
    (FittedLoad.three bases).cuts = settingsAt 2 :=
  (FittedLoad.three_valid bases).saved (by decide)

def threeRows (i : Fin 3) :
    TraceRows (traceSetup 2 (FittedLoad.three FittedLoad.sixBase).cuts i) := by
  rw [three_cuts]
  exact smallRows 2 (by decide) (by decide) i

theorem six_three (base tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (b : ℕ) (hb1 : 1 ≤ b) (hb6 : b ≤ 6) (i : Fin 3) :
    traceAmount base tags threeRows b i = (FittedLoad.storedRatioFolded base tags hits b i).1 :=
  traceAmount_eq base tags hits threeRows b hb1 hb6 i

#print axioms six_three
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
