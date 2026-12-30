import SourceTerminal2752

/-! SourceLean2752.md, Exact dyadic terminal path. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1500
namespace FoldFees

def sourceRow (t : Fin 28) : ℚ :=
  let q := t.val+1
  (∑ k : Fin 3, Load.commonPrice k t *
    ∑ d : Fin 4, Load.unitCap k *
      rootMix (Event.width k) q (fun i =>
        if i = 0 then 0 else
          let A := lanes shelf (2^500) (Event.width k)
          commonPrefix k q A (fun s => (terminalNat shelf HistU16B8N1.catalogue (Event.width k) q d s : ℚ) / 2^1278) 7 ⟨⟨i,0,0,0⟩,0,0,0⟩)) * 10^6

theorem sourceRow_le (t : Fin 28) (lo : 3 ≤ t.val+1) :
    commonPairRow t ≤ sourceRow t := by
  refine (upper t lo).trans ?_
  unfold commonPairRowP sourceRow
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (by unfold Load.commonPrice Load.common; positivity)
  apply sum_le_sum
  intro d _
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  unfold rootMix
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases e : i = 0
  · simp only [e, if_true, le_refl]
  simp only [if_neg e]
  exact commonPrefix_mono (ledger allRanks HistU16B8N1.checked (by positivity : 0 < 2^500)
    (Event.width k) (t.val+1) (by omega))
    (fun s hs => (terminalNat_eq shelf HistU16B8N1.catalogue (Event.width k) (t.val+1) d s (by omega) (by
      have h := hs.1
      simp only [Counts.size] at h
      omega)).le) 7
    (s := ⟨⟨i,0,0,0⟩,0,0,0⟩)
    (by simp [Sound, Counts.size, Nat.lt_succ_iff.mp (mem_range.mp hi)])

#print axioms sourceRow_le
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
