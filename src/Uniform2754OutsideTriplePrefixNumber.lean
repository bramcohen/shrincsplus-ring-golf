import Uniform2754OutsideTripleTensorPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Prefix
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

def reduction (j n : ℕ) : ℚ := if j ≤ 13 then 1/3700 + 2*n/2047 else 4*(n * (1 / ((2^22 / 2049 : ℕ):ℚ)) + 3 * (1 / ((2^min 22 (j+1) / 2049 : ℕ):ℚ)))

def bill : Rates := fun k i =>
  ((i.val+1).descFactorial 3:ℚ) *
    (Load.unitCap k * ∑ j, pointCap j k * reduction j.val (i.val+1)) *
    (2050/2048)^3 * guardOnly (i.val+1)

theorem numeric : tableCost bill * 10^6 ≤ 29480967718496930093587635404 := by decide +kernel
#print axioms numeric
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Prefix
