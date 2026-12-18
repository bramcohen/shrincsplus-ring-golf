import Uniform2754RimArithmeticDef
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 1000000

private theorem r2 : List.range 2 = [0,1] := by decide

variable {T : Moments} {m : ℤ} (h : Tiny T m) (A : ℕ) (p : Pattern) (v : Cut) (d : ℕ)
include h

theorem contract_zero : contract A T p v d 0 0 = 0 := by
  simp [contract,(h v).1]

theorem contract_alias :
    contract A T p v d 0 1 = (kernel p 0 1 1 : ℤ) * m := by
  simp [contract,r2,(h v).1,(h v).2.1,(h v).2.2]

theorem contract_center :
    contract A T p v d 1 0 = (kernel p 1 0 1 : ℤ) * m := by
  simp [contract,r2,(h v).1,(h v).2.2]

omit h in
theorem coeff_alias (t : Word) : coeff p t 0 1 1 = y 0 p t := by
  simp [coeff,r2]

omit h in
theorem coeff_center (t : Word) : coeff p t 1 0 1 = lose 0 p t := by
  simp [coeff,r2,b]

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
