import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticScaleThree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000

private def addFour (b : Cache) (u : Cut) (c h : ℕ) (n : ℤ)
    (e : fastGuardTable u c h = n) : Cache :=
  ⟨fun v i j => if v = u ∧ i = c ∧ j = h then n else b.val v i j,by
    funext v i j
    split
    · next z =>
      rw [z.1,z.2.1,z.2.2,←e,fastGuardTable_eq]
    · rw [b.property]⟩

private def g0031 : ℤ := eval% fastGuardTable (0, 0) 3 1
private theorem g0031_eq : fastGuardTable (0, 0) 3 1 = g0031 := by decide +kernel
private def g0022 : ℤ := eval% fastGuardTable (0, 0) 2 2
private theorem g0022_eq : fastGuardTable (0, 0) 2 2 = g0022 := by decide +kernel
private def g0013 : ℤ := eval% fastGuardTable (0, 0) 1 3
private theorem g0013_eq : fastGuardTable (0, 0) 1 3 = g0013 := by decide +kernel
private def g0004 : ℤ := eval% fastGuardTable (0, 0) 0 4
private theorem g0004_eq : fastGuardTable (0, 0) 0 4 = g0004 := by decide +kernel
private def g0131 : ℤ := eval% fastGuardTable (0, 1) 3 1
private theorem g0131_eq : fastGuardTable (0, 1) 3 1 = g0131 := by decide +kernel
private def g0122 : ℤ := eval% fastGuardTable (0, 1) 2 2
private theorem g0122_eq : fastGuardTable (0, 1) 2 2 = g0122 := by decide +kernel
private def g0113 : ℤ := eval% fastGuardTable (0, 1) 1 3
private theorem g0113_eq : fastGuardTable (0, 1) 1 3 = g0113 := by decide +kernel
private def g0104 : ℤ := eval% fastGuardTable (0, 1) 0 4
private theorem g0104_eq : fastGuardTable (0, 1) 0 4 = g0104 := by decide +kernel
private def g0231 : ℤ := eval% fastGuardTable (0, 2) 3 1
private theorem g0231_eq : fastGuardTable (0, 2) 3 1 = g0231 := by decide +kernel
private def g0222 : ℤ := eval% fastGuardTable (0, 2) 2 2
private theorem g0222_eq : fastGuardTable (0, 2) 2 2 = g0222 := by decide +kernel
private def g0213 : ℤ := eval% fastGuardTable (0, 2) 1 3
private theorem g0213_eq : fastGuardTable (0, 2) 1 3 = g0213 := by decide +kernel
private def g0204 : ℤ := eval% fastGuardTable (0, 2) 0 4
private theorem g0204_eq : fastGuardTable (0, 2) 0 4 = g0204 := by decide +kernel
private def g1031 : ℤ := eval% fastGuardTable (1, 0) 3 1
private theorem g1031_eq : fastGuardTable (1, 0) 3 1 = g1031 := by decide +kernel
private def g1022 : ℤ := eval% fastGuardTable (1, 0) 2 2
private theorem g1022_eq : fastGuardTable (1, 0) 2 2 = g1022 := by decide +kernel
private def g1013 : ℤ := eval% fastGuardTable (1, 0) 1 3
private theorem g1013_eq : fastGuardTable (1, 0) 1 3 = g1013 := by decide +kernel
private def g1004 : ℤ := eval% fastGuardTable (1, 0) 0 4
private theorem g1004_eq : fastGuardTable (1, 0) 0 4 = g1004 := by decide +kernel
private def g1131 : ℤ := eval% fastGuardTable (1, 1) 3 1
private theorem g1131_eq : fastGuardTable (1, 1) 3 1 = g1131 := by decide +kernel
private def g1122 : ℤ := eval% fastGuardTable (1, 1) 2 2
private theorem g1122_eq : fastGuardTable (1, 1) 2 2 = g1122 := by decide +kernel
private def g1113 : ℤ := eval% fastGuardTable (1, 1) 1 3
private theorem g1113_eq : fastGuardTable (1, 1) 1 3 = g1113 := by decide +kernel
private def g1104 : ℤ := eval% fastGuardTable (1, 1) 0 4
private theorem g1104_eq : fastGuardTable (1, 1) 0 4 = g1104 := by decide +kernel
private def g1231 : ℤ := eval% fastGuardTable (1, 2) 3 1
private theorem g1231_eq : fastGuardTable (1, 2) 3 1 = g1231 := by decide +kernel
private def g1222 : ℤ := eval% fastGuardTable (1, 2) 2 2
private theorem g1222_eq : fastGuardTable (1, 2) 2 2 = g1222 := by decide +kernel
private def g1213 : ℤ := eval% fastGuardTable (1, 2) 1 3
private theorem g1213_eq : fastGuardTable (1, 2) 1 3 = g1213 := by decide +kernel
private def g1204 : ℤ := eval% fastGuardTable (1, 2) 0 4
private theorem g1204_eq : fastGuardTable (1, 2) 0 4 = g1204 := by decide +kernel
private def g2031 : ℤ := eval% fastGuardTable (2, 0) 3 1
private theorem g2031_eq : fastGuardTable (2, 0) 3 1 = g2031 := by decide +kernel
private def g2022 : ℤ := eval% fastGuardTable (2, 0) 2 2
private theorem g2022_eq : fastGuardTable (2, 0) 2 2 = g2022 := by decide +kernel
private def g2013 : ℤ := eval% fastGuardTable (2, 0) 1 3
private theorem g2013_eq : fastGuardTable (2, 0) 1 3 = g2013 := by decide +kernel
private def g2004 : ℤ := eval% fastGuardTable (2, 0) 0 4
private theorem g2004_eq : fastGuardTable (2, 0) 0 4 = g2004 := by decide +kernel
private def g2131 : ℤ := eval% fastGuardTable (2, 1) 3 1
private theorem g2131_eq : fastGuardTable (2, 1) 3 1 = g2131 := by decide +kernel
private def g2122 : ℤ := eval% fastGuardTable (2, 1) 2 2
private theorem g2122_eq : fastGuardTable (2, 1) 2 2 = g2122 := by decide +kernel
private def g2113 : ℤ := eval% fastGuardTable (2, 1) 1 3
private theorem g2113_eq : fastGuardTable (2, 1) 1 3 = g2113 := by decide +kernel
private def g2104 : ℤ := eval% fastGuardTable (2, 1) 0 4
private theorem g2104_eq : fastGuardTable (2, 1) 0 4 = g2104 := by decide +kernel
private def g2231 : ℤ := eval% fastGuardTable (2, 2) 3 1
private theorem g2231_eq : fastGuardTable (2, 2) 3 1 = g2231 := by decide +kernel
private def g2222 : ℤ := eval% fastGuardTable (2, 2) 2 2
private theorem g2222_eq : fastGuardTable (2, 2) 2 2 = g2222 := by decide +kernel
private def g2213 : ℤ := eval% fastGuardTable (2, 2) 1 3
private theorem g2213_eq : fastGuardTable (2, 2) 1 3 = g2213 := by decide +kernel
private def g2204 : ℤ := eval% fastGuardTable (2, 2) 0 4
private theorem g2204_eq : fastGuardTable (2, 2) 0 4 = g2204 := by decide +kernel
def reducedFour : Cache :=
  (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour (addFour threeCache
    (0, 0) 3 1 g0031 g0031_eq)
    (0, 0) 2 2 g0022 g0022_eq)
    (0, 0) 1 3 g0013 g0013_eq)
    (0, 0) 0 4 g0004 g0004_eq)
    (0, 1) 3 1 g0131 g0131_eq)
    (0, 1) 2 2 g0122 g0122_eq)
    (0, 1) 1 3 g0113 g0113_eq)
    (0, 1) 0 4 g0104 g0104_eq)
    (0, 2) 3 1 g0231 g0231_eq)
    (0, 2) 2 2 g0222 g0222_eq)
    (0, 2) 1 3 g0213 g0213_eq)
    (0, 2) 0 4 g0204 g0204_eq)
    (1, 0) 3 1 g1031 g1031_eq)
    (1, 0) 2 2 g1022 g1022_eq)
    (1, 0) 1 3 g1013 g1013_eq)
    (1, 0) 0 4 g1004 g1004_eq)
    (1, 1) 3 1 g1131 g1131_eq)
    (1, 1) 2 2 g1122 g1122_eq)
    (1, 1) 1 3 g1113 g1113_eq)
    (1, 1) 0 4 g1104 g1104_eq)
    (1, 2) 3 1 g1231 g1231_eq)
    (1, 2) 2 2 g1222 g1222_eq)
    (1, 2) 1 3 g1213 g1213_eq)
    (1, 2) 0 4 g1204 g1204_eq)
    (2, 0) 3 1 g2031 g2031_eq)
    (2, 0) 2 2 g2022 g2022_eq)
    (2, 0) 1 3 g2013 g2013_eq)
    (2, 0) 0 4 g2004 g2004_eq)
    (2, 1) 3 1 g2131 g2131_eq)
    (2, 1) 2 2 g2122 g2122_eq)
    (2, 1) 1 3 g2113 g2113_eq)
    (2, 1) 0 4 g2104 g2104_eq)
    (2, 2) 3 1 g2231 g2231_eq)
    (2, 2) 2 2 g2222 g2222_eq)
    (2, 2) 1 3 g2213 g2213_eq)
    (2, 2) 0 4 g2204 g2204_eq)
#print axioms reducedFour
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
