import Uniform2754RimArithmeticScaleBanksClosed2752
import Uniform2754RimArithmeticScaleJoin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
section
def bank9 : Bank 9 := ScaleDirect.bank9
def bank7 : Bank 7 := ScaleDirect.bank7
def bank5 : Bank 5 := ScaleDirect.bank5
def bank3 : Bank 3 := ScaleDirect.bank3

end

theorem numerator_joined (c h : ℕ) :
    numerator c h =
    joinedPool bank9 bank7 179 (joinedPool bank5 bank3 56 guards) (0,0) c h := by
  rw [joinedPool_eq,joinedPool_eq]
  rfl

#print axioms numerator_joined
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
