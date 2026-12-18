import Uniform2754RimArithmeticScaleContract

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
namespace Quadratic

private theorem uptoOne : List.range 2 = [0,1] := by decide
private theorem uptoTwo : List.range 3 = [0,1,2] := by decide

theorem coeff00 (p : Pattern) (t : Word) : coeff p t 0 0 0 = 1 := by
  simp [coeff]

theorem coeff021 (p : Pattern) (t : Word) :
    coeff p t 0 2 1 = 2 * (x 0 p t * y 0 p t) := by
  simp [coeff,uptoOne,Nat.choose]; ring

theorem coeff022 (p : Pattern) (t : Word) :
    coeff p t 0 2 2 = y 0 p t * y 0 p t := by
  simp [coeff,uptoTwo,pow_two,Nat.choose]

theorem coeff111 (p : Pattern) (t : Word) :
    coeff p t 1 1 1 = a p t * y 0 p t + b p t * x 0 p t := by
  simp [coeff,uptoOne]

theorem coeff112 (p : Pattern) (t : Word) :
    coeff p t 1 1 2 = b p t * y 0 p t := by
  simp [coeff,uptoTwo,Nat.choose]

theorem doubleSum (L : List (Word × ℕ)) (g : Word → ℕ) :
    (L.map fun z => z.2 * (2 * g z.1)).sum =
      2 * (L.map fun z => z.2 * g z.1).sum := by
  induction L with
  | nil => rfl
  | cons z L ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem k00 (p : Pattern) : kernel p 0 0 0 = 32400^78 * 2025 := by
  simp only [kernel,coeff00,mul_one,Nat.sub_zero]
  exact congrArg (32400^78 * ·) rankTotals.2

end Quadratic
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
