import Uniform2752RetainLateRates
import Uniform2752RetainPairFee

/-! The coefficientwise fee comparison carried through the common free-rate prefix:
`commonPairRow t ≤ commonPairRowC t`, where `commonPairRowC` uses the contracted pair price
`pairGroupedC` (front maxima over all first masks, rear maxima over nonempty masks and keys,
the unit for the empty rear). What remains for `CommonPairRows` is the evaluation
`commonPairRowC t ≤ pairCap t` at the 26 charged loads; with it,
`fun t lo => (commonPairRow_le t lo).trans (rows t lo)` is `CommonPairRows`. -/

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

theorem commonRate_nonneg (k : Fin 3) (b : Fin 11) : 0 ≤ commonRate k b :=
  (currentPos ..).trans (current_le_commonRate k b)

theorem commonPrefix_mono {k : Fin 3} {q : ℕ} {A : PairCharges} {D : EndCharges}
    {V W : Marked → ℚ} (ac : Accounts (Event.width k) q A D)
    (hVW : ∀ s, Sound s q → V s ≤ W s) (p : ℕ) {s : Marked} (hs : Sound s q) :
    commonPrefix k q A V p s ≤ commonPrefix k q A W p s := by
  induction p generalizing s with
  | zero => exact hVW s hs
  | succ p ih =>
    let b : Fin 11 := ⟨7-(p+1), by omega⟩
    rw [commonPrefix, commonPrefix]
    unfold ChainRim.pairedStep
    apply ChainRim.planOrder (commonRate_nonneg ..) hs
    intro n t c r
    split
    · apply sum_le_sum
      intro j hj
      have jle := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have nn (z) : 0 ≤ A b ∅ s.base.lit n t j z :=
        (le_max_left ..).trans (ac.safe b (by unfold b; simp; omega) ∅ _ _ _
          r.1 r.fit.2.1 _ jle z)
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (ih (hs.advance r jle (by decide) (fun _ => rfl))) (nn false)
      · by_cases eq : j = s.base.lit+n
        · subst j
          simp only [ac.stop, zero_mul, le_refl]
        exact mul_le_mul_of_nonneg_left (ih (hs.advance r jle le_rfl (fun h => (eq h).elim))) (nn true)
    exact le_rfl

/-- `commonPairRow` with the contracted pair price. -/
def commonPairRowC (t : Fin 28) : ℚ :=
  let q := t.val+1
  (∑ k : Fin 3, Load.commonPrice k t *
    ∑ d : Fin 4, Load.unitCap k *
      rootMix (Event.width k) q (fun i =>
        if i = 0 then 0 else
          let A := lanes shelf (2^500) (Event.width k)
          let D := finalLane HistU16B8N1.catalogue (2^500)
          commonPrefix k q A (pairGroupedC q d A D) 7 ⟨⟨i,0,0,0⟩,0,0,0⟩)) * 10^6

theorem commonPairRow_le (t : Fin 28) (lo : 3 ≤ t.val+1) :
    commonPairRow t ≤ commonPairRowC t := by
  unfold commonPairRow commonPairRowC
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
    (fun s hs => pairGrouped_le_C (t.val+1) d _ _ s (by
      have h := hs.1
      simp only [Counts.size] at h
      omega)) 7
    (s := ⟨⟨i,0,0,0⟩,0,0,0⟩)
    (by simp [Sound, Counts.size, Nat.lt_succ_iff.mp (mem_range.mp hi)])

#print axioms commonPairRow_le

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
