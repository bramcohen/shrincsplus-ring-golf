import Mathlib.Data.Rat.Floor
import Uniform2754ChainPhysicalInvoiceFit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section

/-- Late prices use ticks of 2⁻²⁰ μG. This is the only adjustable late cap. -/
def batchedLateTicks : ℕ := 893386752

def batchedTargets : Prices exactRows :=
  { Prices.targets exactRows with warm := 951624/1000, late := (batchedLateTicks:ℚ)/2^20 }

/-- Round the total upward to a thousandth of a μG. -/
def batchedUpper : ℚ := (⌈batchedTargets.total * 1000⌉ : ℚ) / 1000

def batchedReserve : ℚ := 62378397285/10^7 - batchedUpper - 1011982/1000

theorem batchedLegacy : (870209284 : ℚ) ≤ batchedLateTicks := by decide +kernel

theorem batchedRoom :
    batchedTargets.warm - (Prices.targets exactRows).warm = 31527/1000 ∧
    batchedTargets.total ≤ batchedUpper ∧
    batchedUpper + 1011982/1000 + batchedReserve = 62378397285/10^7 ∧
    0 ≤ batchedReserve := by decide +kernel

theorem batchedFit (h : Inputs batchedTargets)
    (deep : largeBill (during deepRate) ≤ (1011982/1000) / 10^6) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain := by
  refine fit h deep Prices.room.1 ?_
  linarith only [batchedRoom.2.1,batchedRoom.2.2.1,batchedRoom.2.2.2]
#print axioms batchedFit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
