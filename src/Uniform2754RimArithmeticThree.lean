import Uniform2754RimArithmeticEarlyTotal
import Uniform2754RimArithmeticEndLaterSide

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
set_option maxRecDepth 18000

theorem earlierCache_eq : earlierCache = later :=
  patch_eq (patch_eq (patch_eq core_eq later03) side02L) side02R

theorem numerator03 : numerator 0 3 = (get (lookup candidate78 0) 3 : ℤ) :=
  (early_sum earlierCache_eq).symm.trans early_checked

#print axioms numerator03
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
