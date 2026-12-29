import Uniform2752LargeOriginalCaps
import Uniform2752LargeDateCaps
import Uniform2752LargePortSpill

/-!
# The heavy bill from four pointwise estimates

Each hypothesis is local to one live width and load. The final hypothesis
also fixes the date. First and Middle use the single exit saving at
(width 32, load 29) from Uniform2752LargePortExit. The spill term is
outside the middle price. No aggregate numerical input is required.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
namespace LargePort

def firstPrice : Row := revised firstOriginal 1518252
def midPrice : Row := revised middleOriginal 29459

theorem firstPrice_sum : below firstPrice ≤ 388974387 := by
  rw [firstPrice, revised_sum]
  exact (sub_le_sub firstOriginal_sum (le_refl (1518252 : ℚ))).trans (by norm_num)

theorem midPrice_sum : below midPrice ≤ 9256927 := by
  rw [midPrice, revised_sum]
  exact (sub_le_sub middleOriginal_sum (le_refl (29459 : ℚ))).trans (by norm_num)

structure Pointwise : Prop where
  sweep : ∀ k i, i ∈ range 98 → live k i → 46 ≤ i+1 →
    W k (i+1) * rp k (i+1) ≤ sweepTicks k (i+1)
  first : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
    W k (i+1) * mass (range 26) k (i+1) ≤ firstPrice k (i+1)
  middle : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
    W k (i+1) * mass (Ico 26 36) k (i+1) ≤
      midPrice k (i+1) + W k (i+1) * middleSpill k (i+1)
  finalDate : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
    ∀ j ∈ Ico 36 44, W k (i+1) * prob (i+1) (deepAt j k (i+1)) ≤
      dateCap k (i+1) j

/-- Only the sum of the nine labels is consumed. Store the combined ceiling
in one slot. The middle residual may be negative, since only its sum with
the spill has to bound the probability. -/
def direct : Prices where
  regular := rp
  early := mass (range 26)
  middle := fun k q => mass (Ico 26 36) k q - middleSpill k q
  spill := middleSpill
  sw := fun k q => sweepTicks k q
  firstTicks := firstPrice
  midTicks := midPrice
  lastTicks := fun k q j b => if b = 0 then dateCap k q j else 0

theorem last_direct (k : Fin 3) (q j : ℕ) :
    last direct k q j = dateCap k q j := by
  simp [last, direct]

theorem physical_direct (h : Pointwise) : Physical direct where
  sweep := fun _ _ _ _ _ => le_rfl
  first := fun _ _ _ _ _ => le_rfl
  mid := by
    intro k i _ _ _
    simp only [direct, sub_add_cancel, le_refl]
  finalDate := by
    intro k i hi hl hq j hj
    rw [last_direct]
    exact h.finalDate k i hi hl hq j hj

theorem arithmetic_direct (h : Pointwise) : Arithmetic direct := by
  obtain ⟨a,b,c⟩ := sweepCaps (p := direct.sw) (fun _ _ _ _ _ => le_rfl)
  have late := dateBounds direct (fun k i _ _ _ j _ => (last_direct k (i+1) j).le)
  refine ⟨h.sweep, h.first, ?_, a, b, c, firstPrice_sum, midPrice_sum,
    spillTotal, finalCap direct late⟩
  intro k i hi hl hq
  change W k (i+1) * (mass (Ico 26 36) k (i+1) - middleSpill k (i+1)) ≤ midPrice k (i+1)
  rw [mul_sub]
  exact sub_le_iff_le_add.mpr (h.middle k i hi hl hq)

theorem heavy_of_pointwise (h : Pointwise) : 10^6 * largeBill coreHeavy ≤ 71358/100 :=
  heavy (physical_direct h) (arithmetic_direct h)

end LargePort
end
end Short2755.Primary.RootGame.Alias29.Reentry
