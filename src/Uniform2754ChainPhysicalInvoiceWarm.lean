import Mathlib.Data.Rat.Floor
import Uniform2754ChainPhysicalInvoiceFit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section

/-- Late prices use ticks of 2⁻²⁰ μG. This is the only adjustable late cap. -/
def warmLateTicks : ℕ := 1199570944

/-- The batched targets with the certified warm bound 958.920 in place of the forecast 951.624. -/
def warmTargets : Prices exactRows :=
  { Prices.targets exactRows with
    gap := 50813/100
    warm := 958920/1000
    late := (warmLateTicks:ℚ)/2^20 }

/-- Round the total upward to a thousandth of a μG. -/
def warmUpper : ℚ := (⌈warmTargets.total * 1000⌉ : ℚ) / 1000

/-- The high-load allowance includes one μG for the ordered early cells. -/
def warmDeep : ℚ := 1012982/1000

def warmReserve : ℚ := 62378397285/10^7 - warmUpper - warmDeep

theorem warmLegacy : (870209284 : ℚ) ≤ warmLateTicks := by decide +kernel

theorem warmRoom :
    warmTargets.warm - (Prices.targets exactRows).warm = 38823/1000 ∧
    warmTargets.total ≤ warmUpper ∧
    warmUpper + warmDeep + warmReserve = 62378397285/10^7 ∧
    0 ≤ warmReserve := by decide +kernel

theorem warmDeepCap : warmDeep ≤ 273258277/10^5 := by decide +kernel

theorem warmFit (h : Inputs warmTargets)
    (deep : largeBill (during deepRate) ≤ (warmDeep) / 10^6) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain := by
  refine fit h deep warmDeepCap ?_
  linarith only [warmRoom.2.1,warmRoom.2.2.1,warmRoom.2.2.2]
#print axioms warmFit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
