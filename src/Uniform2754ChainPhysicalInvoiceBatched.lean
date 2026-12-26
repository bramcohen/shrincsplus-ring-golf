import Mathlib.Data.Rat.Floor
import Uniform2754ChainPhysicalInvoiceFit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section

/-- Late prices use ticks of 2⁻²⁰ μG. This is the only adjustable late cap. -/
def batchedLateTicks : ℕ := 1199570944

def batchedTargets : Prices exactRows :=
  { Prices.targets exactRows with
    gap := 50813/100
    warm := 958920/1000
    late := (batchedLateTicks:ℚ)/2^20 }

/-- Round the total upward to a thousandth of a μG. -/
def batchedUpper : ℚ := (⌈batchedTargets.total * 1000⌉ : ℚ) / 1000

/-- The high-load allowance includes one μG for the ordered early cells. -/
def batchedDeep : ℚ := 1012982/1000

def batchedReserve : ℚ := 62378397285/10^7 - batchedUpper - batchedDeep

theorem batchedLegacy : (870209284 : ℚ) ≤ batchedLateTicks := by decide +kernel

theorem batchedRoom :
    batchedTargets.warm - (Prices.targets exactRows).warm = 38823/1000 ∧
    batchedTargets.total ≤ batchedUpper ∧
    batchedUpper + batchedDeep + batchedReserve = 62378397285/10^7 ∧
    0 ≤ batchedReserve := by decide +kernel

theorem batchedDeepCap : batchedDeep ≤ 273258277/10^5 := by decide +kernel

theorem batchedFit (h : Inputs batchedTargets)
    (deep : largeBill (during deepRate) ≤ (batchedDeep) / 10^6) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain := by
  refine fit h deep batchedDeepCap ?_
  linarith only [batchedRoom.2.1,batchedRoom.2.2.1,batchedRoom.2.2.2]
#print axioms batchedFit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
