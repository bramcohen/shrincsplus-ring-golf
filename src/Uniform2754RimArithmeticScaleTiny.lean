import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticScaleGuard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

abbrev Cache := {T : Moments // T = guards}

private def basicCache : Cache :=
  ⟨fun u c h => if c+h ≤ 1 then guards u c h else fastGuardTable u c h,by
    funext u c h
    simp only [fastGuardTable_eq,ite_self]⟩

private def addEntry (b : Cache) (u : Cut) (c h : ℕ) (n : ℤ)
    (e : fastGuardTable u c h = n) : Cache :=
  ⟨fun v i j => if v = u ∧ i = c ∧ j = h then n else b.val v i j,by
    funext v i j
    split
    · next z =>
      rw [z.1,z.2.1,z.2.2,←e,fastGuardTable_eq]
    · rw [b.property]⟩

private def entry0002 : ℤ := eval% fastGuardTable (0,0) 0 2
private theorem entry0002_checked : fastGuardTable (0,0) 0 2 = entry0002 := by decide +kernel

private def entry0011 : ℤ := eval% fastGuardTable (0,0) 1 1
private theorem entry0011_checked : fastGuardTable (0,0) 1 1 = entry0011 := by decide +kernel

private def entry0102 : ℤ := eval% fastGuardTable (0,1) 0 2
private theorem entry0102_checked : fastGuardTable (0,1) 0 2 = entry0102 := by decide +kernel

private def entry0111 : ℤ := eval% fastGuardTable (0,1) 1 1
private theorem entry0111_checked : fastGuardTable (0,1) 1 1 = entry0111 := by decide +kernel

private def entry0202 : ℤ := eval% fastGuardTable (0,2) 0 2
private theorem entry0202_checked : fastGuardTable (0,2) 0 2 = entry0202 := by decide +kernel

private def entry0211 : ℤ := eval% fastGuardTable (0,2) 1 1
private theorem entry0211_checked : fastGuardTable (0,2) 1 1 = entry0211 := by decide +kernel

private def entry1002 : ℤ := eval% fastGuardTable (1,0) 0 2
private theorem entry1002_checked : fastGuardTable (1,0) 0 2 = entry1002 := by decide +kernel

private def entry1011 : ℤ := eval% fastGuardTable (1,0) 1 1
private theorem entry1011_checked : fastGuardTable (1,0) 1 1 = entry1011 := by decide +kernel

private def entry1102 : ℤ := eval% fastGuardTable (1,1) 0 2
private theorem entry1102_checked : fastGuardTable (1,1) 0 2 = entry1102 := by decide +kernel

private def entry1111 : ℤ := eval% fastGuardTable (1,1) 1 1
private theorem entry1111_checked : fastGuardTable (1,1) 1 1 = entry1111 := by decide +kernel

private def entry1202 : ℤ := eval% fastGuardTable (1,2) 0 2
private theorem entry1202_checked : fastGuardTable (1,2) 0 2 = entry1202 := by decide +kernel

private def entry1211 : ℤ := eval% fastGuardTable (1,2) 1 1
private theorem entry1211_checked : fastGuardTable (1,2) 1 1 = entry1211 := by decide +kernel

private def entry2002 : ℤ := eval% fastGuardTable (2,0) 0 2
private theorem entry2002_checked : fastGuardTable (2,0) 0 2 = entry2002 := by decide +kernel

private def entry2011 : ℤ := eval% fastGuardTable (2,0) 1 1
private theorem entry2011_checked : fastGuardTable (2,0) 1 1 = entry2011 := by decide +kernel

private def entry2102 : ℤ := eval% fastGuardTable (2,1) 0 2
private theorem entry2102_checked : fastGuardTable (2,1) 0 2 = entry2102 := by decide +kernel

private def entry2111 : ℤ := eval% fastGuardTable (2,1) 1 1
private theorem entry2111_checked : fastGuardTable (2,1) 1 1 = entry2111 := by decide +kernel

private def entry2202 : ℤ := eval% fastGuardTable (2,2) 0 2
private theorem entry2202_checked : fastGuardTable (2,2) 0 2 = entry2202 := by decide +kernel

private def entry2211 : ℤ := eval% fastGuardTable (2,2) 1 1
private theorem entry2211_checked : fastGuardTable (2,2) 1 1 = entry2211 := by decide +kernel

def mixedCache : Cache :=
  (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry (addEntry basicCache
    (0,0) 0 2 entry0002 entry0002_checked)
    (0,0) 1 1 entry0011 entry0011_checked)
    (0,1) 0 2 entry0102 entry0102_checked)
    (0,1) 1 1 entry0111 entry0111_checked)
    (0,2) 0 2 entry0202 entry0202_checked)
    (0,2) 1 1 entry0211 entry0211_checked)
    (1,0) 0 2 entry1002 entry1002_checked)
    (1,0) 1 1 entry1011 entry1011_checked)
    (1,1) 0 2 entry1102 entry1102_checked)
    (1,1) 1 1 entry1111 entry1111_checked)
    (1,2) 0 2 entry1202 entry1202_checked)
    (1,2) 1 1 entry1211 entry1211_checked)
    (2,0) 0 2 entry2002 entry2002_checked)
    (2,0) 1 1 entry2011 entry2011_checked)
    (2,1) 0 2 entry2102 entry2102_checked)
    (2,1) 1 1 entry2111 entry2111_checked)
    (2,2) 0 2 entry2202 entry2202_checked)
    (2,2) 1 1 entry2211 entry2211_checked)
#print axioms mixedCache
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
