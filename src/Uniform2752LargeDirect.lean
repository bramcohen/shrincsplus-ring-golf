import Uniform2752LargeOriginalCaps
import Uniform2752LargeDateCaps
import Uniform2752LargePortSpill

/-!
# The heavy bill from four pointwise estimates

Each hypothesis is local to one live width and load. The final hypothesis
also fixes the date. First and Middle use the unsplit original prices from
Uniform2752LargeOriginalCaps. The spill term is outside the middle price.
No aggregate numerical input is required.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
namespace LargePort

def firstPrice : Row := fun k q => (firstOriginal k q : ℚ)
def midPrice : Row := fun k q => (middleOriginal k q : ℚ)

theorem firstPrice_sum : below firstPrice ≤ 390492639 :=
  firstOriginal_sum

theorem midPrice_sum : below midPrice ≤ 9286386 :=
  middleOriginal_sum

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

theorem prob_not_keepAll (k : Fin 3) (q : ℕ) :
    prob q (fun a r => ¬ keepAll k q a r) = 0 := by
  unfold prob keepAll Masks.ind
  simp [avg]

theorem heavy_of_pointwise_exact (h : Pointwise) :
    10^6 * largeBill coreHeavy ≤ 94299704561 / 158334976 := by
  have hs_le : ∀ k : Fin 3, sweepSum rp k ≤ above (fun k q => (sweepTicks k q : ℚ)) k := by
    intro k
    unfold sweepSum above
    refine sum_le_sum fun i hi => ?_
    split_ifs with e
    · exact h.sweep k i hi e.1 e.2
    · exact le_rfl
  obtain ⟨a, b, c⟩ := sweepCaps (p := fun k q => (sweepTicks k q : ℚ)) (fun _ _ _ _ _ => le_rfl)
  have hs : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ 46 ≤ i + 1 then
      2^20 * 10^6 * weightW k (i+1) * unionProb k (i+1) else 0) ≤ 5284316 :=
    sweep_row rp (fun _ _ _ _ => le_rfl)
      ((hs_le 0).trans a) ((hs_le 1).trans b) ((hs_le 2).trans c)
  have he_direct : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
      2^20 * 10^6 * weightW k (i+1) * (prob (i+1) (fun a r => ¬ keepAll k (i+1) a r) +
        ∑ j ∈ range 26, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ keepAll k (i+1) a r))
      else 0) ≤ 390492639 := by
    simp_rw [prob_not_keepAll, zero_add]
    simp only [keepAll, and_true]
    change below (fun k q => W k q * mass (range 26) k q) ≤ 390492639
    exact (below_mono fun k i hi hl hq => h.first k i hi hl hq).trans firstPrice_sum
  have hm_direct : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
      2^20 * 10^6 * weightW k (i+1) *
        ∑ j ∈ Ico 26 36, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ keepAll k (i+1) a r)
      else 0) ≤ 9307628 := by
    simp only [keepAll, and_true]
    change below (fun k q => W k q * mass (Ico 26 36) k q) ≤ 9307628
    have h1 : below (fun k q => W k q * mass (Ico 26 36) k q) ≤
        below (fun k q => midPrice k q + W k q * middleSpill k q) :=
      below_mono fun k i hi hl hq => h.middle k i hi hl hq
    rw [below_add midPrice (fun k q => W k q * middleSpill k q)] at h1
    exact h1.trans ((add_le_add midPrice_sum spillTotal).trans (by norm_num))
  have hf_direct : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
      2^20 * 10^6 * weightW k (i+1) * ∑ j ∈ Ico 36 44, prob (i+1) (deepAt j k (i+1))
      else 0) ≤ 114961936 := by
    change below (fun k q => W k q * mass (Ico 36 44) k q) ≤ 114961936
    have late := dateBounds direct (fun k i _ _ _ j _ => (last_direct k (i+1) j).le)
    refine le_trans ?_ (finalCap direct late)
    refine below_mono fun k i hi hl hq => ?_
    unfold mass tailRow
    rw [Finset.mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [last_direct]
    exact h.finalDate k i hi hl hq j hj
  have hb := HeavyBillParts.both_le
  have hd := large_rows keepAll 5284316 390492639 9307628 114961936
    hs he_direct hm_direct hf_direct
  rw [coreSplit, mul_add]
  have hsum : (109 * 4002 / 4379 : ℚ) +
      (5284316 + 390492639 + 9307628 + 114961936) / 2^20 =
      94299704561 / 158334976 := by norm_num
  linarith

theorem heavy_of_pointwise (h : Pointwise) : 10^6 * largeBill coreHeavy ≤ 71358/100 :=
  (heavy_of_pointwise_exact h).trans (by norm_num)

#print axioms prob_not_keepAll
#print axioms heavy_of_pointwise_exact
#print axioms heavy_of_pointwise

end LargePort
end
end Short2755.Primary.RootGame.Alias29.Reentry
