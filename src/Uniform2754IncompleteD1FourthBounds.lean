import Uniform2754IncompleteD1FourthBank
import Uniform2754IncompleteD1FourthAnchor
import Uniform2754IncompleteD1EmptyCases

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open LateCount.Full.Alive.Prefix LateCount.Full.Alive.Prefix.LoadFamily
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly.Stem.D1
set_option maxRecDepth 16000

theorem fourthPlan : ∀ k : Fin 3, plan 4 k = [] := by decide +kernel

theorem fourthPrices {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64) (z : ℕ × ℕ) :
    anchorCost rankPrice ⟨u,28,4⟩ z ≤ (fourthCap 28 (fourthData u) z : ℚ) / 2^256 :=
  fourthChecked hu (fourthTable hu) z

def fourthCellsCost (i : Fin 28) (k : Fin 3) :=
  upperTable (16*2^k.val) (i.val+1) (fourthCap 28 (fourthData (16*2^k.val)))

theorem fourthBounds (i : Fin 28) (k : Fin 3) (h : 4 ≤ i.val+1)
    (profile : ℕ × ℕ → ℕ) (hp : ∀ z, profile z = fullProfile (i.val+1) 768 z) :
    (1 + ∑ z ∈ classPairs (i.val+1), fourthCellsCost i k z) * 9^(i.val+1) < 2^768 ∧
    ∀ d ≤ i.val+1, (d.factorial : ℚ) * digit 768 d
      (∑ z ∈ classPairs (i.val+1), fourthCellsCost i k z * profile z) *
      (degreeScale k.val 5 / 2048)^d *
      (Load.commonPrice k i * (Load.unitCap k * 2) * 10^6 * 2^192) ≤
        (digit 352 (i.val+1-d) (fourthWord i k) : ℚ) * upperScale (16*2^k.val) (i.val+1) := by
  have ht : 0 < 2048*(16*2^k.val-1) := by fin_cases k <;> decide
  have rate : degreeScale k.val 5 = degreeScale k.val 2 := by
    unfold degreeScale
    rw [max_eq_right (by decide : 5 ≤ (11:ℕ)),max_eq_right (by decide : 2 ≤ (11:ℕ))]
  rw [rate]
  exact fullSound ht (ampDenPos k) (shortRateExact k) (ampPooled i k) profile hp (fourthBank i k h)

#print axioms fourthPlan
#print axioms fourthPrices
#print axioms fourthBounds
end Uniform2754.D1.Fresh
