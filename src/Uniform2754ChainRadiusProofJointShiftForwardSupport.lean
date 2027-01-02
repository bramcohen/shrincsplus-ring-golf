import Uniform2754ChainRadiusProofJointShiftForwardCore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial.Flex Paired
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 32000

theorem singleCost_le_on_sound {u q : ℕ} {A : PairCharges} {D : EndCharges}
    (accounts : Accounts u q A D) {E F : Fin 11 → Marked → ℚ}
    (order : ∀ b : Fin 11, b.val ≤ 7 → ∀ s, Sound s q → E b s ≤ F b s)
    (p : ℕ) {s : Marked} (sound : Sound s q) :
    singleCost u q A E p s ≤ singleCost u q A F p s := by
  induction p generalizing s with
  | zero => exact order 7 (by decide) s sound
  | succ p ih =>
    let b : Fin 11 := ⟨7 - (p + 1), by omega⟩
    have hb : b.val < 8 := by dsimp [b]; omega
    simp only [singleCost]
    refine add_le_add ?_ (order b (by omega) s sound)
    change pairedStep s q 26 (current u b) (A b ∅ s.base.lit)
      (fun j n t c z => singleCost u q A E p (s.step j n t c z)) ≤
      pairedStep s q 26 (current u b) (A b ∅ s.base.lit)
        (fun j n t c z => singleCost u q A F p (s.step j n t c z))
    unfold pairedStep
    apply planOrder (currentPos u b) sound
    intro n t c reach
    by_cases small : n < 26
    · simp only [if_pos small]
      apply sum_le_sum
      intro j mem
      have hj : j ≤ s.base.lit + n := Nat.lt_succ_iff.mp (mem_range.mp mem)
      have coeff (z : Bool) : 0 ≤ A b ∅ s.base.lit n t j z :=
        (le_max_left ..).trans (accounts.safe b hb ∅ _ _ _ reach.1 reach.fit.2.1 j hj z)
      have off := sound.advance reach hj (show (0 : ℕ) ≤ 1 by decide) (fun _ => rfl)
      refine add_le_add (mul_le_mul_of_nonneg_left (ih off) (coeff false)) ?_
      by_cases boundary : j = s.base.lit + n
      · simp only [boundary, accounts.stop, zero_mul, le_refl]
      · have on := sound.advance reach hj (show (1 : ℕ) ≤ 1 by decide)
          (fun eq => (boundary eq).elim)
        exact mul_le_mul_of_nonneg_left (ih on) (coeff true)
    · simp only [if_neg small, le_refl]

theorem measuredFor_le_on_sound {E F : LossDeck}
    (order : ∀ (i : Fin 3) (q : ℕ), 3 ≤ q → q ≤ 28 → ∀ (d : Fin 4)
      (b : Fin 11), b.val ≤ 7 → ∀ s, Sound s q → E i q d b s ≤ F i q d b s)
    (t : Fin 28) : measuredFor E t ≤ measuredFor F t := by
  unfold measuredFor
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by unfold Load.commonPrice Load.common; positivity)
  by_cases low : t.val + 1 ≤ 2
  · simp only [forwardEq, singleRate, if_pos low, le_refl]
  simp only [forwardEq, singleRate, if_neg low]
  apply sum_le_sum
  intro d _
  apply mul_le_mul_of_nonneg_left _ (Load.capPos i)
  unfold rootMix
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro j mem
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have accounts := ledger allRanks HistU16B8N1.checked (by positivity : 0 < (2 : ℕ)^500)
    (Event.width i) (t.val + 1) t.isLt
  have sound : Sound ⟨⟨j,0,0,0⟩,0,0,0⟩ (t.val + 1) := by
    simpa [Sound, Counts.size] using (Nat.lt_succ_iff.mp (mem_range.mp mem))
  exact singleCost_le_on_sound accounts (order i (t.val + 1) (by omega) t.isLt d) 7 sound

#print axioms singleCost_le_on_sound
#print axioms measuredFor_le_on_sound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
