import Uniform2754LightThreeMiddle
import Uniform2754LightThreeStored

/-! UNTESTED. Checkpoint index zero pays stage five. Each width can be checked independently. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def middleStrip (base tags : Fin 3 → ℕ → Menu) (a : ℕ → Fin 3 → ℕ) (i : Fin 3) :=
  (List.range 5).all fun n =>
    middleCheck (5-n) i (threeStored base tags i (n+1)) (a (5-n) i)

theorem middleStrip_iff (base tags : Fin 3 → ℕ → Menu) (a : ℕ → Fin 3 → ℕ) (i : Fin 3) :
    middleStrip base tags a i = true ↔
      ∀ b, 1 ≤ b → b ≤ 5 →
        middleCheck b i (threeExtend base (threeStored base tags) i (6-b)) (a b i) = true := by
  simp only [middleStrip, List.all_eq_true, List.mem_range]
  constructor
  · intro rows b lo hi
    have h := rows (5-b) (by omega)
    rw [show 5-(5-b) = b by omega, show 5-b+1 = 6-b by omega] at h
    rw [threeExtend, if_neg (by omega)]
    exact h
  · intro rows n hn
    have h := rows (5-n) (by omega) (by omega)
    rw [threeExtend, if_neg (by omega), show 6-(5-n) = n+1 by omega] at h
    exact h

#print axioms middleStrip_iff
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
