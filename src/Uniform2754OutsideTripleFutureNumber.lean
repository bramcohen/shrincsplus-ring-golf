import Uniform2754OutsideTripleTensorPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Later
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

def reduction (j n : ℕ) : ℚ := if j ≤ 13 then 1/3700 + 2*n/2047 else 1

def bill : Rates := fun k i =>
  ((i.val+1).descFactorial 3:ℚ) *
    (Load.unitCap k * ∑ j, pointCap j k * reduction j.val (i.val+1)) *
    (2050/2048)^3 * guardOnly (i.val+1)

theorem numeric : tableCost bill * 10^6 ≤ 196553490202195662057474342856 := by decide +kernel
#print axioms numeric
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Later
