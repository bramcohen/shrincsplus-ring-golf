import Uniform2754RimArithmeticDefDoubleValues
import Uniform2754RimArithmeticDefHalf
import Uniform2754RimArithmeticDefOne

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 1400000

def massDouble (c i : ℕ) := parityDigit c 2 i (doublePairs c)

theorem massDouble_eq (c i : ℕ) (hc : c ≤ 76) :
    massDouble c i = selections 4 (fun p => (kernel (opened p) c 2 i : ℤ)) := by
  rw [massDouble,doublePairs_eq _ hc,doublePair]
  simp only [doublePacked,doubleBank_eval]
  exact parityDigit_eq opened (by simp [opened]) c 2 i (by omega)

theorem massDouble_pool (c i : ℕ) (hc : c ≤ 76) :
    massDouble c i = Pool.eval Pool.massPatterns (fun p => (kernel p c 2 i : ℤ)) := by
  rw [massDouble_eq c i hc]
  exact massOpened_eq (fun p => (kernel p c 2 i : ℤ))

#print axioms massDouble_pool
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
