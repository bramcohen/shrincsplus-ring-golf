import Uniform2754IncompleteD1FifthBank
import Uniform2754IncompleteD1FifthAnchor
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

theorem fifthPlan : ∀ k : Fin 3, plan 5 k = [] := by decide +kernel

theorem fifthPrices {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64) (z : ℕ × ℕ) (hz : z.1 ≤ 28) :
    anchorCost rankPrice ⟨u,28,5⟩ z ≤ (singleCap (fifthData u) z : ℚ) / 2^256 :=
  fifthChecked hu z hz

def fifthCellsCost (i : Fin 28) (k : Fin 3) :=
  upperTable (16*2^k.val) (i.val+1) (singleCap (fifthData (16*2^k.val)))

theorem fifthBounds (i : Fin 28) (k : Fin 3) (h : 4 ≤ i.val+1)
    (profile : ℕ × ℕ → ℕ) (hp : ∀ c, profile (c,1) = singleProfile (i.val+1) 768 c) :
    (1 + ∑ z ∈ classPairs (i.val+1), fifthCellsCost i k z) * 9^(i.val+1) < 2^768 ∧
    ∀ d ≤ i.val+1, (d.factorial : ℚ) * digit 768 d
      (∑ z ∈ classPairs (i.val+1), fifthCellsCost i k z * profile z) *
      (degreeScale k.val 6 / 2048)^d *
      (Load.commonPrice k i * (Load.unitCap k * 2) * 10^6 * 2^192) ≤
        (digit 352 (i.val+1-d) (fifthWord i k) : ℚ) * upperScale (16*2^k.val) (i.val+1) := by
  have ht : 0 < 2048*(16*2^k.val-1) := by fin_cases k <;> decide
  have rate : degreeScale k.val 6 = degreeScale k.val 2 := by
    unfold degreeScale
    rw [max_eq_right (by decide : 6 ≤ (11:ℕ)),max_eq_right (by decide : 2 ≤ (11:ℕ))]
  rw [rate]
  exact singleSound (by omega : i.val+1 ≤ 28) ht (ampDenPos k) (shortRateExact k) (ampPooled i k) profile hp (fifthBank i k h)

#print axioms fifthPlan
#print axioms fifthPrices
#print axioms fifthBounds
end Uniform2754.D1.Fresh
