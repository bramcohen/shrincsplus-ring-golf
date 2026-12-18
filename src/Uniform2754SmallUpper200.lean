import Uniform2754SmallUpper
import Uniform2754SmallUpperHint
namespace Uniform2754.Small.Digits.Upper
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 2400000
def v2000 : List ℤ := eval% Generator.hintUpper 32 1 0 0 0
theorem p2000 : page 2 0 0 0 = v2000 := by decide +kernel
def v2001 : List ℤ := eval% Generator.hintUpper 32 1 0 0 1
theorem p2001 : page 2 0 0 1 = v2001 := by decide +kernel
def v2002 : List ℤ := eval% Generator.hintUpper 32 1 0 0 2
theorem p2002 : page 2 0 0 2 = v2002 := by decide +kernel
def v2003 : List ℤ := eval% Generator.hintUpper 32 1 0 0 3
theorem p2003 : page 2 0 0 3 = v2003 := by decide +kernel
def v2004 : List ℤ := eval% Generator.hintUpper 32 1 0 0 4
theorem p2004 : page 2 0 0 4 = v2004 := by decide +kernel
def v2005 : List ℤ := eval% Generator.hintUpper 32 1 0 0 5
theorem p2005 : page 2 0 0 5 = v2005 := by decide +kernel
def v2006 : List ℤ := eval% Generator.hintUpper 32 1 0 0 6
theorem p2006 : page 2 0 0 6 = v2006 := by decide +kernel
def v2007 : List ℤ := eval% Generator.hintUpper 32 1 0 0 7
theorem p2007 : page 2 0 0 7 = v2007 := by decide +kernel
def a200 : List ℤ := eval% stack 0 [v2000,v2001,v2002,v2003,v2004,v2005,v2006,v2007]
theorem b200 : band 2 0 0 = a200 := by
  change stack 0 [page 2 0 0 0,page 2 0 0 1,page 2 0 0 2,page 2 0 0 3,page 2 0 0 4,page 2 0 0 5,page 2 0 0 6,page 2 0 0 7] = _
  rw [p2000,p2001,p2002,p2003,p2004,p2005,p2006,p2007]
  decide +kernel
#print axioms b200
end Uniform2754.Small.Digits.Upper
