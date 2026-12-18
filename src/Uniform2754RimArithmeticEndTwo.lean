import Uniform2754RimArithmeticDef

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 1000000

private theorem rangeTwo : List.range 2 = [0,1] := by decide
private theorem rangeThree : List.range 3 = [0,1,2] := by decide

variable {T : Moments} {m : ℤ} (h : Tiny T m) (A : ℕ) (p : Pattern) (v : Cut) (d : ℕ)
include h

/-- With two primary helpers, the quadratic term in the blocked cost
vanishes because the input has zero constant coefficient. -/
theorem contract_02 :
    contract A T p v d 0 2 =
      (kernel p 0 0 0 : ℤ) * T v 0 2 +
      2 * (kernel p 0 1 1 : ℤ) * (((A:ℤ)-d) * m + T v 1 1) +
      (kernel p 0 2 1 : ℤ) * m + (kernel p 0 2 2 : ℤ) * T v 2 0 := by
  simp [contract,rangeTwo,rangeThree,(h v).1,(h v).2.1,(h v).2.2]
  ring

/-- The same linear combination of blocked cost and the mixed moment
occurs when the first helper starts at the center. -/
theorem contract_11 :
    contract A T p v d 1 1 =
      (kernel p 1 0 1 : ℤ) * (((A:ℤ)-d) * m + T v 1 1) +
      (kernel p 1 1 1 : ℤ) * m + (kernel p 1 1 2 : ℤ) * T v 2 0 := by
  simp [contract,rangeTwo,rangeThree,(h v).1,(h v).2.1,(h v).2.2]
  ring

theorem contract_20 :
    contract A T p v d 2 0 =
      (kernel p 2 0 1 : ℤ) * m + (kernel p 2 0 2 : ℤ) * T v 2 0 := by
  simp [contract,rangeThree,(h v).1,(h v).2.2]

#print axioms contract_02
#print axioms contract_11
#print axioms contract_20
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
