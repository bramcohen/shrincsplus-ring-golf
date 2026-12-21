import Uniform2754IncompleteD1SingleBank
import Uniform2754IncompleteD1EmptyCases

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly.Stem.D1
set_option maxRecDepth 16000

theorem firstActive : ∀ i : Fin 28, ∀ k : Fin 3, 4 ≤ i.val+1 →
    (i,1,k) ∉ emptyCases → firstLoad k ≤ i.val+1 := by decide +kernel

def firstCost (i : Fin 28) (k : Fin 3) :=
  upperTable (16*2^k.val) (i.val+1) (singleCap (firstData (16*2^k.val)))

theorem firstBounds (i : Fin 28) (k : Fin 3) (h : firstLoad k ≤ i.val+1)
    (profile : ℕ × ℕ → ℕ) (hp : ∀ c, profile (c,1) = singleProfile (i.val+1) 768 c) :
    (1 + ∑ z ∈ classPairs (i.val+1), firstCost i k z) * 9^(i.val+1) < 2^768 ∧
    ∀ d ≤ i.val+1, (d.factorial : ℚ) * digit 768 d
      (∑ z ∈ classPairs (i.val+1), firstCost i k z * profile z) *
      (degreeScale k.val 2 / 2048)^d *
      (Load.commonPrice k i * (Load.unitCap k * 2) * 10^6 * 2^192) ≤
        (digit 352 (i.val+1-d) (firstWord i k) : ℚ) * upperScale (16*2^k.val) (i.val+1) := by
  have ht : 0 < 2048*(16*2^k.val-1) := by fin_cases k <;> decide
  exact singleSound (by omega : i.val+1 ≤ 28) ht (ampDenPos k)
    (shortRateExact k) (ampPooled i k) profile hp (firstBank i k h)

#print axioms firstActive
#print axioms firstBounds
end Uniform2754.D1.Fresh
