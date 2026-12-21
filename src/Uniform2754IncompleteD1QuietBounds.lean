import Uniform2754IncompleteD1QuietBank
import Uniform2754IncompleteD1QuietAnchor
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

theorem quietActiveLoad (i : Fin 28) (k : Fin 3) (j : Fin 44) (hl : j = 2 ∨ j = 3)
    (hq : 4 ≤ i.val+1) (ne : (i,j,k) ∉ emptyCases) : quietNeed k j.val ≤ i.val+1 := by
  have ok : ∀ a : Fin 28, ∀ b : Fin 3, 4 ≤ a.val+1 →
      (a,2,b) ∉ emptyCases → quietNeed b 2 ≤ a.val+1 := by decide +kernel
  rcases hl with rfl | rfl
  · exact ok i k hq ne
  exact hq

theorem quietPlan : ∀ k : Fin 3, plan 2 k = [] ∧ plan 3 k = [] := by decide +kernel

theorem quietPrices {last u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64)
    (hl : last = 2 ∨ last = 3) (z : ℕ × ℕ) :
    anchorCost rankPrice ⟨u,28,last⟩ z ≤ (singleCap (quietData u last) z : ℚ) / 2^256 := by
  have h := quietChecked hu (by omega : last-1 ≤ 2) (quietTable hu hl) z
  rw [show last-1+1 = last by omega] at h
  exact h

def quietCellsCost (i : Fin 28) (k : Fin 3) (last : ℕ) :=
  upperTable (16*2^k.val) (i.val+1) (singleCap (quietData (16*2^k.val) last))

theorem quietBounds (i : Fin 28) (k : Fin 3) (last : ℕ)
    (hl : last = 2 ∨ last = 3) (h : quietNeed k last ≤ i.val+1)
    (profile : ℕ × ℕ → ℕ) (hp : ∀ c, profile (c,1) = singleProfile (i.val+1) 768 c) :
    (1 + ∑ z ∈ classPairs (i.val+1), quietCellsCost i k last z) * 9^(i.val+1) < 2^768 ∧
    ∀ d ≤ i.val+1, (d.factorial : ℚ) * digit 768 d
      (∑ z ∈ classPairs (i.val+1), quietCellsCost i k last z * profile z) *
      (degreeScale k.val (last+1) / 2048)^d *
      (Load.commonPrice k i * (Load.unitCap k * 2) * 10^6 * 2^192) ≤
        (digit 352 (i.val+1-d) (quietWord i k last) : ℚ) * upperScale (16*2^k.val) (i.val+1) := by
  have ht : 0 < 2048*(16*2^k.val-1) := by fin_cases k <;> decide
  have rate : degreeScale k.val (last+1) = degreeScale k.val 2 := by
    unfold degreeScale
    rw [max_eq_right (by omega : last+1 ≤ 11),max_eq_right (by decide : 2 ≤ (11:ℕ))]
  rw [rate]
  exact singleSound (by omega : i.val+1 ≤ 28) ht (ampDenPos k)
    (shortRateExact k) (ampPooled i k) profile hp (quietBank i k last hl h)

#print axioms quietActiveLoad
#print axioms quietPlan
#print axioms quietPrices
#print axioms quietBounds
end Uniform2754.D1.Fresh
