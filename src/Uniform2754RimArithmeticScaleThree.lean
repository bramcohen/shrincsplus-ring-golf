import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticScaleOne
import Uniform2754RimArithmeticScaleTiny
import Uniform2754RimArithmeticScaleDuo
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000
private def initialThree : Cache :=
  ⟨fun v i j =>
    if j=1 ∧ i≤77 ∧ v=(0,0) then oneGuardValues[i]?.getD 0
    else if j=1 ∧ i≤77 ∧ v=(0,1) then sideGuardValues[i]?.getD 0
    else if j=1 ∧ i≤77 ∧ v=(1,0) then sideGuardValues[i]?.getD 0
    else if j=2 ∧ i≤76 ∧ v=(0,0) then twoGuardValues[i]?.getD 0
    else mixedCache.val v i j,by
    funext v i j
    split
    · next z => rw [z.1,z.2.2,oneGuard_eq i z.2.1]
    split
    · next z => rw [z.1,z.2.2,leftGuard_eq i z.2.1]
    split
    · next z => rw [z.1,z.2.2,rightGuard_eq i z.2.1]
    split
    · next z => rw [z.1,z.2.2,twoGuard_eq i z.2.1]
    rw [mixedCache.property]⟩

private def cacheThree (b : Cache) (u : Cut) (c h : ℕ) (n : ℤ)
    (e : fastGuardTable u c h = n) : Cache :=
  ⟨fun v i j => if v = u ∧ i = c ∧ j = h then n else b.val v i j,by
    funext v i j
    split
    · next z =>
      rw [z.1,z.2.1,z.2.2,←e,fastGuardTable_eq]
    · rw [b.property]⟩
private def g0003 : ℤ := eval% fastGuardTable (0, 0) 0 3
private theorem g0003_eq : fastGuardTable (0, 0) 0 3 = g0003 := by decide +kernel
private def g0112 : ℤ := eval% fastGuardTable (0, 1) 1 2
private theorem g0112_eq : fastGuardTable (0, 1) 1 2 = g0112 := by decide +kernel
private def g0103 : ℤ := eval% fastGuardTable (0, 1) 0 3
private theorem g0103_eq : fastGuardTable (0, 1) 0 3 = g0103 := by decide +kernel
private def g0221 : ℤ := eval% fastGuardTable (0, 2) 2 1
private theorem g0221_eq : fastGuardTable (0, 2) 2 1 = g0221 := by decide +kernel
private def g0212 : ℤ := eval% fastGuardTable (0, 2) 1 2
private theorem g0212_eq : fastGuardTable (0, 2) 1 2 = g0212 := by decide +kernel
private def g0203 : ℤ := eval% fastGuardTable (0, 2) 0 3
private theorem g0203_eq : fastGuardTable (0, 2) 0 3 = g0203 := by decide +kernel
private def g1012 : ℤ := eval% fastGuardTable (1, 0) 1 2
private theorem g1012_eq : fastGuardTable (1, 0) 1 2 = g1012 := by decide +kernel
private def g1003 : ℤ := eval% fastGuardTable (1, 0) 0 3
private theorem g1003_eq : fastGuardTable (1, 0) 0 3 = g1003 := by decide +kernel
private def g1121 : ℤ := eval% fastGuardTable (1, 1) 2 1
private theorem g1121_eq : fastGuardTable (1, 1) 2 1 = g1121 := by decide +kernel
private def g1112 : ℤ := eval% fastGuardTable (1, 1) 1 2
private theorem g1112_eq : fastGuardTable (1, 1) 1 2 = g1112 := by decide +kernel
private def g1103 : ℤ := eval% fastGuardTable (1, 1) 0 3
private theorem g1103_eq : fastGuardTable (1, 1) 0 3 = g1103 := by decide +kernel
private def g1221 : ℤ := eval% fastGuardTable (1, 2) 2 1
private theorem g1221_eq : fastGuardTable (1, 2) 2 1 = g1221 := by decide +kernel
private def g1212 : ℤ := eval% fastGuardTable (1, 2) 1 2
private theorem g1212_eq : fastGuardTable (1, 2) 1 2 = g1212 := by decide +kernel
private def g1203 : ℤ := eval% fastGuardTable (1, 2) 0 3
private theorem g1203_eq : fastGuardTable (1, 2) 0 3 = g1203 := by decide +kernel
private def g2021 : ℤ := eval% fastGuardTable (2, 0) 2 1
private theorem g2021_eq : fastGuardTable (2, 0) 2 1 = g2021 := by decide +kernel
private def g2012 : ℤ := eval% fastGuardTable (2, 0) 1 2
private theorem g2012_eq : fastGuardTable (2, 0) 1 2 = g2012 := by decide +kernel
private def g2003 : ℤ := eval% fastGuardTable (2, 0) 0 3
private theorem g2003_eq : fastGuardTable (2, 0) 0 3 = g2003 := by decide +kernel
private def g2121 : ℤ := eval% fastGuardTable (2, 1) 2 1
private theorem g2121_eq : fastGuardTable (2, 1) 2 1 = g2121 := by decide +kernel
private def g2112 : ℤ := eval% fastGuardTable (2, 1) 1 2
private theorem g2112_eq : fastGuardTable (2, 1) 1 2 = g2112 := by decide +kernel
private def g2103 : ℤ := eval% fastGuardTable (2, 1) 0 3
private theorem g2103_eq : fastGuardTable (2, 1) 0 3 = g2103 := by decide +kernel
private def g2221 : ℤ := eval% fastGuardTable (2, 2) 2 1
private theorem g2221_eq : fastGuardTable (2, 2) 2 1 = g2221 := by decide +kernel
private def g2212 : ℤ := eval% fastGuardTable (2, 2) 1 2
private theorem g2212_eq : fastGuardTable (2, 2) 1 2 = g2212 := by decide +kernel
private def g2203 : ℤ := eval% fastGuardTable (2, 2) 0 3
private theorem g2203_eq : fastGuardTable (2, 2) 0 3 = g2203 := by decide +kernel
def threeCache : Cache :=
  (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree (cacheThree initialThree
   (0, 0) 0 3 g0003 g0003_eq)
   (0, 1) 1 2 g0112 g0112_eq)
   (0, 1) 0 3 g0103 g0103_eq)
   (0, 2) 2 1 g0221 g0221_eq)
   (0, 2) 1 2 g0212 g0212_eq)
   (0, 2) 0 3 g0203 g0203_eq)
   (1, 0) 1 2 g1012 g1012_eq)
   (1, 0) 0 3 g1003 g1003_eq)
   (1, 1) 2 1 g1121 g1121_eq)
   (1, 1) 1 2 g1112 g1112_eq)
   (1, 1) 0 3 g1103 g1103_eq)
   (1, 2) 2 1 g1221 g1221_eq)
   (1, 2) 1 2 g1212 g1212_eq)
   (1, 2) 0 3 g1203 g1203_eq)
   (2, 0) 2 1 g2021 g2021_eq)
   (2, 0) 1 2 g2012 g2012_eq)
   (2, 0) 0 3 g2003 g2003_eq)
   (2, 1) 2 1 g2121 g2121_eq)
   (2, 1) 1 2 g2112 g2112_eq)
   (2, 1) 0 3 g2103 g2103_eq)
   (2, 2) 2 1 g2221 g2221_eq)
   (2, 2) 1 2 g2212 g2212_eq)
   (2, 2) 0 3 g2203 g2203_eq)
#print axioms threeCache
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
