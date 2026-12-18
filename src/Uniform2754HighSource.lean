import Uniform2754HighSourceOrdered
import Uniform2754HighSourceEndpoint
import Uniform2754HighSourceTargets
import Uniform2754HighSourceCoarse
import Uniform2754HighSourcePay

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
variable (k : Fin 3) (n : ℕ)

def firstPrice (j : ℕ) (g : ℚ) :=
  (firstReplay (Event.width k) n j:ℚ) / (255 * ((Event.width k:ℚ)*510)^n) * (g/2048)^j

theorem firstPriceEq (j : ℕ) (g : ℚ) : ordered k n j g = firstPrice k n j g := by
  rw [orderedEq,initialRate,firstPrice,replayEq,topTotal]
  simp only [Nat.cast_ofNat,show (2:ℚ)*Event.width k*255=Event.width k*510 by ring]

theorem firstZero :
    avg (fun a : Bucket n => avg (fun x : Ticket => Masks.ind (directMiss k a x))) =
    firstPrice k n 0 1 := by
  rw [swapAvg (fun a x => Masks.ind (directMiss k a x)),←firstPriceEq]
  simp [ordered,marked,weight]

theorem firstCost : occurrenceCost (deepAt 0) k n ≤ Load.unitCap k * firstPrice k n 0 1 := by
  rw [occurrenceCost,avgTimes,←firstZero]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro a
  apply avgMono
  intro x
  by_cases h : deepAt 0 k n a x
  · have m : directMiss k a x := h.2.2.1
    simp [Masks.ind,h,m]
  simp only [Masks.ind,if_neg h]
  split <;> norm_num

theorem firstTransfer (D : Finset ℕ) (c : ℕ → ℚ) (g extra : ℚ)
    (h : occurrenceCost (deepAt 0) k n ≤
      Load.unitCap k * (extra + ∑ j ∈ D, c j * ordered k n j g)) :
    occurrenceCost (deepAt 0) k n ≤
      Load.unitCap k * (extra + ∑ j ∈ D, c j * firstPrice k n j g) := by
  simpa only [firstPriceEq] using h

#print axioms highBaseline
#print axioms activationTail
#print axioms firstPriceEq
#print axioms firstCost
#print axioms firstTransfer
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
