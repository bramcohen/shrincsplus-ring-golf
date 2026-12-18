import Uniform2754WorkerThreeFold
import Uniform2754OrdinaryHistorySplitThree

namespace Uniform2754.ThreeFold
open Short2755.Primary.RootGame.Alias29
open Reentry Reentry.Ordinary2754 Reentry.Ordinary2754.Triple
open BlockFold
noncomputable section

/-- Outstanding physical obligation for a chosen model. -/
def physicalDomination (j : ℕ) (k : Fin 3) (i : Fin 28) (g : Fin 3 ↪ Fin (i.val+1))
    (R : ThreeFold.Rates) (pre terminal : ℕ → ℕ → ℚ) : Prop :=
  (((i.val+1).descFactorial 3 : ℚ) * ∑ s : Fin 3, pinCost j k (s,g)) ≤
    Load.unitCap k * (1025/1024 * direct (i.val+1) j R pre terminal)

variable {j : ℕ} {k : Fin 3} {i : Fin 28} {g : Fin 3 ↪ Fin (i.val+1)}
    {R : ThreeFold.Rates} {pre terminal : ℕ → ℕ → ℚ}

theorem fromPins (h : physicalDomination j k i g R pre terminal) :
    occurrenceCost (shape j 3) k (i.val+1) ≤
      Load.unitCap k * (1025/1024 * direct (i.val+1) j R pre terminal) :=
  (fixedThree j k g).trans h

def scale (k : Fin 3) (i : Fin 28) (v : ℚ) :=
  10^6 * Load.commonPrice k i * (Load.unitCap k * (1025/1024 * v))

def units (k : Fin 3) (i : Fin 28) (V : ℚ) := ⌈scale k i V * 10^12⌉₊

private theorem load_nn (k : Fin 3) (i : Fin 28) : 0 ≤ 10^6 * Load.commonPrice k i := by
  unfold Load.commonPrice Load.common
  positivity

theorem roundingBound (k : Fin 3) (i : Fin 28) {v V : ℚ} (h : v ≤ V) :
    scale k i v ≤ (units k i V : ℚ) / 10^12 := by
  have hm : scale k i v ≤ scale k i V :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (by norm_num)) (Load.capPos k)) (load_nn k i)
  apply hm.trans
  rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 10^12)]
  exact Nat.le_ceil _

theorem cellBound (h : physicalDomination j k i g R pre terminal)
    (hp : ∀ a f, 0 ≤ pre a f) {top : Values}
    (hr : Reach (kernel (i.val+1+2) R) (blocks j) (seed (i.val+1+2) terminal) top) :
    10^6 * Load.commonPrice k i * occurrenceCost (shape j 3) k (i.val+1) ≤
      (units k i (price (i.val+2) j pre top) : ℚ) / 10^12 :=
  (mul_le_mul_of_nonneg_left (fromPins h) (load_nn k i)).trans
    (roundingBound k i (direct_le (i.val+1) j R hp hr))

#print axioms fromPins
#print axioms roundingBound
#print axioms cellBound
end
end Uniform2754.ThreeFold
