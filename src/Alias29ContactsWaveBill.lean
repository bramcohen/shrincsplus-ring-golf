import Alias29ContactsWaveCases
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
def special (k : Fin 3) : Finset ℕ := if k=0 then {68,69} else if k=1 then {72} else ∅
def rowWave (k : Fin 3) (i : ℕ) :=
  Load.common k.val (i+1) * (if 28 < i+1 then shortWave k (i+1) else 0)
theorem sparseWave (k : Fin 3) :
    Load.unscaled (fun n => if 28<n then shortWave k n else 0) k =
      ∑ j ∈ special k, rowWave k j := by
  symm
  change ∑ j ∈ special k, rowWave k j = ∑ j ∈ range 98, rowWave k j
  apply sum_subset
  · intro i e
    unfold special at e
    split_ifs at e <;> simp at e <;> simp <;> omega
  intro j _ nz
  have u : ¬(edgeCut k ≤ j+1 ∧ j+1 < cut k) := by
    unfold edgeCut cut
    unfold special at nz
    split_ifs at * <;> simp at nz <;> omega
  simp [rowWave,shortWave,u]
theorem shortBound : largeBill shortWave ≤ 141/10^6 := by
  rw [largeBill,Fin.sum_univ_three,sparseWave,sparseWave,sparseWave]
  simp only [show special 0 = {68,69} by rfl,show special 1 = {72} by rfl,
    show special 2 = ∅ by rfl,sum_empty,sum_singleton,sum_insert (by decide : 68 ∉ ({69} : Finset ℕ))]
  decide +kernel

theorem largePlus (x y : RawRates) :
    largeBill (fun k i => x k i + y k i) = largeBill x + largeBill y := by
  have h (j : ℕ) (a b : ℚ) :
      (if 28<j then a+b else 0) = (if 28<j then a else 0) + (if 28<j then b else 0) := by
    split <;> simp
  unfold largeBill Load.unscaled
  dsimp only
  simp only [h,mul_add,sum_add_distrib]

def coreHeavy : RawRates := fun k n =>
  if n < edgeCut k then avg (External.regular k n) else 0
theorem reducedHeavy : actualHeavy.pooledCost ≤ largeBill coreHeavy + 168/10^6 := by
  have h : actualHeavy.pooledCost ≤ largeBill
      (fun k i => coreHeavy k i + (shortWave k i + coarse k i)) := by
    rw [largeSplit]
    apply largeMonotone
    intro k n _ _
    rw [←regularSplit]
    have l : edgeCut k ≤ cut k := by unfold edgeCut cut;split_ifs <;> omega
    by_cases u : n < edgeCut k
    · have d : n < cut k := u.trans_le l
      simp [coreHeavy,shortWave,coarse,u,not_le.mpr u,not_le.mpr d]
    by_cases v : n < cut k
    · have a := waveCase k n (le_of_not_gt u) v
      simpa only [coreHeavy,coarse,if_neg u,if_neg (not_le.mpr v),zero_add,add_zero] using a
    simp only [coreHeavy,coarse,shortWave,if_neg u,if_pos (le_of_not_gt v),v,and_false,if_false,
      zero_add]
    exact upperGuard k n
  rw [largePlus,largePlus] at h
  refine h.trans (add_le_add le_rfl ((add_le_add shortBound safeTail).trans ?_))
  norm_num
#print axioms reducedHeavy
end
end Short2755.Primary.RootGame.Alias29.Reentry

-- rss41003
