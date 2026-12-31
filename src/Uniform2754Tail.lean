import Uniform2754TailWave
namespace Short2755.Primary.RootGame.Alias29.Reentry.Tail2754
open Finset Contacts PhysicalRanks Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 19000

def coarse : RawRates := fun k n => if cutoff k ≤ n then Load.unitCap k * price n else 0
def summand (k : Fin 3) (j : ℕ) :=
  if cutoff k ≤ j+1 then Load.pooled k (j+1)*_root_.Alias29.Header.Price.Tail2754.top (j+1) else 0
def integerSum (k : Fin 3) := ((List.range 98).map (summand k)).sum
def scalar (k : Fin 3) := Load.unitCap k / (2^200 * (_root_.Alias29.Header.Price.Tail2754.bot:ℚ))

theorem splitTail (k : Fin 3) :
    Load.unscaled (fun n => if 28<n then coarse k n else 0) k =
      (integerSum k:ℚ) * scalar k := by
  unfold Load.unscaled integerSum
  rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range,Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  dsimp only [coarse,summand]
  by_cases h : cutoff k ≤ j+1
  · have u : 28 < j+1 := by unfold cutoff at h; omega
    rw [if_pos u,if_pos h,if_pos h,Load.common,price,scalar,Nat.cast_mul]
    ring
  simp [h]
def pricePart (k : Fin 3) := (npos k:ℚ) * ((integerSum k:ℚ)*scalar k)
theorem exactTail : largeBill coarse = pricePart 0 + pricePart 1 + pricePart 2 := by
  simp only [largeBill,splitTail,Fin.sum_univ_three,pricePart]
theorem safeTail : largeBill coarse ≤ 99/10^8 := by
  rw [exactTail]
  decide +kernel
def special (k : Fin 3) : Finset ℕ := if k=0 then {68,69,70,71,72,73} else if k=1 then {72,73} else {73}
def rowWave (k : Fin 3) (i : ℕ) :=
  Load.common k.val (i+1) * (if 28 < i+1 then wave k (i+1) else 0)
theorem sparseWave (k : Fin 3) :
    Load.unscaled (fun n => if 28<n then wave k n else 0) k =
      ∑ j ∈ special k, rowWave k j := by
  symm
  change ∑ j ∈ special k, rowWave k j = ∑ j ∈ range 98, rowWave k j
  apply sum_subset
  · intro i e
    unfold special at e
    split_ifs at e <;> simp at e <;> simp <;> omega
  intro j _ nz
  have u : ¬(edgeCut k ≤ j+1 ∧ j+1 < cutoff k) := by
    unfold edgeCut cutoff
    unfold special at nz
    split_ifs at * <;> simp at nz <;> omega
  simp [rowWave,wave,u]
theorem shortBound : largeBill wave ≤ 9101/10^8 := by
  rw [largeBill,Fin.sum_univ_three,sparseWave,sparseWave,sparseWave]
  simp [special]
  decide +kernel

theorem reducedHeavy : actualHeavy.pooledCost ≤ largeBill coreHeavy + 92/10^6 := by
  have h : actualHeavy.pooledCost ≤ largeBill
      (fun k i => coreHeavy k i + (wave k i + coarse k i)) := by
    rw [largeSplit]
    apply largeMonotone
    intro k n _ _
    rw [←regularSplit]
    have l : edgeCut k ≤ cutoff k := by unfold edgeCut cutoff;split_ifs <;> omega
    by_cases u : n < edgeCut k
    · have d : n < cutoff k := u.trans_le l
      simp [coreHeavy,wave,coarse,u,not_le.mpr u,not_le.mpr d]
    by_cases v : n < cutoff k
    · have a := waveCase k n (le_of_not_gt u) v
      simpa only [coreHeavy,coarse,if_neg u,if_neg (not_le.mpr v),zero_add,add_zero] using a
    simp only [coreHeavy,coarse,wave,if_neg u,if_pos (le_of_not_gt v),v,and_false,if_false,
      zero_add]
    exact upperGuard k n (by unfold cutoff at v; omega)
  rw [largePlus,largePlus] at h
  refine h.trans (add_le_add le_rfl ((add_le_add shortBound safeTail).trans ?_))
  norm_num

theorem scaled : (151/138:ℚ) * actualHeavy.pooledCost ≤
    151/138 * largeBill coreHeavy + 101/10^6 := by
  have h := mul_le_mul_of_nonneg_left reducedHeavy (by norm_num : (0:ℚ) ≤ 151/138)
  rw [mul_add] at h
  exact h.trans (add_le_add le_rfl (by norm_num))

#print axioms reducedHeavy
#print axioms scaled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Tail2754

-- rss41003
