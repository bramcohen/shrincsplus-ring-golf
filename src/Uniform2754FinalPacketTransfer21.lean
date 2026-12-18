import Uniform2754FinalPacketInstall21
namespace Alias29.U2754.Images
open Finset Short2755.Windows ShrincsGolf ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 35000

open scoped ENNReal
open Alias29.Images.FieldTree
theorem fieldCount_pos : 0 < fieldCount := by
  apply Finset.prod_pos
  intro i _
  exact pow_pos (by decide +kernel : 0 < P_F) _

variable (seed : BitVec 128) (D : Finset Query) (cover : ∀ a,request seed a ∈ D)
theorem installedTransfer (reward : (↥D → BitVec 256) → ℝ) (run : RawTable → ℚ)
    (pay : (Packet → List ℕ) → ℚ) (nn : ∀ a ∈ layouts, 0 ≤ pay a)
    (perRaw : ∀ r, (𝔼 z, reward (install seed D cover r z)) ≤ (run r:ℝ))
    (cost : ∀ a ∈ layouts, (∑ r : RawTable with unpackCoefficients r = a, run r) ≤
      ((univ.filter fun r : RawTable => unpackCoefficients r = a).card : ℚ) * pay a)
    (ideal : ℝ≥0∞)
    (matchesIdeal : ENNReal.ofReal ((∑ a ∈ layouts, pay a : ℚ) / (fieldCount:ℝ)) ≤ ideal) :
    ENNReal.ofReal (𝔼 h, reward h) ≤ ENNReal.ofReal (biasFactor:ℝ) * ideal := by
  have h := installedAverage seed D cover reward run pay nn perRaw cost
  have pos : 0 < (fieldCount:ℝ) := Nat.cast_pos.mpr fieldCount_pos
  have b : 0 ≤ (biasFactor:ℝ) := Rat.cast_nonneg.mpr (by unfold biasFactor; positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left matchesIdeal (by exact bot_le))
  rw [← ENNReal.ofReal_mul b, ← mul_div_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ pos).mpr
  rw [Rat.cast_mul] at h
  exact h
#print axioms installedTransfer
end
end Alias29.U2754.Images
