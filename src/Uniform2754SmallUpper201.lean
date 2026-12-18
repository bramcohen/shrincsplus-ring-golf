import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2010 : List ℤ := eval% Generator.hintUpper 32 1 0 1 0
theorem p2010 : page 2 0 1 0 = v2010 := by decide +kernel
def v2011 : List ℤ := eval% Generator.hintUpper 32 1 0 1 1
theorem p2011 : page 2 0 1 1 = v2011 := by decide +kernel
def v2012 : List ℤ := eval% Generator.hintUpper 32 1 0 1 2
theorem p2012 : page 2 0 1 2 = v2012 := by decide +kernel
def v2013 : List ℤ := eval% Generator.hintUpper 32 1 0 1 3
theorem p2013 : page 2 0 1 3 = v2013 := by decide +kernel
def v2014 : List ℤ := eval% Generator.hintUpper 32 1 0 1 4
theorem p2014 : page 2 0 1 4 = v2014 := by decide +kernel
def v2015 : List ℤ := eval% Generator.hintUpper 32 1 0 1 5
theorem p2015 : page 2 0 1 5 = v2015 := by decide +kernel
def v2016 : List ℤ := eval% Generator.hintUpper 32 1 0 1 6
theorem p2016 : page 2 0 1 6 = v2016 := by decide +kernel
def v2017 : List ℤ := eval% Generator.hintUpper 32 1 0 1 7
theorem p2017 : page 2 0 1 7 = v2017 := by decide +kernel
def a201 : List ℤ := eval% stack 0 [v2010,v2011,v2012,v2013,v2014,v2015,v2016,v2017]
theorem b201 : band 2 0 1 = a201 := by
  change stack 0 [page 2 0 1 0,page 2 0 1 1,page 2 0 1 2,page 2 0 1 3,page 2 0 1 4,page 2 0 1 5,page 2 0 1 6,page 2 0 1 7] = _
  rw [p2010,p2011,p2012,p2013,p2014,p2015,p2016,p2017]
  decide +kernel
#print axioms b201
end Uniform2754.Small.Digits.Upper
