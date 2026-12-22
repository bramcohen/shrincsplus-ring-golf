import Uniform2754LightMiddleAmount
import Uniform2754LightStoredMenuBridge
import Uniform2754LightStageAmounts

/-! UNTESTED. `storedRatioFolded_middle`: for `1 ≤ b ≤ 5` the numerator of `storedRatioFolded base tags hits b i` is `middleAmount`
of the width, the ordinary and wild counts at age `b-1`, and the bases and tags of that width, from `storedRatioFolded_amount`
and `foldedSparse_stored`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

open _root_.Uniform2754.LightInteriorFixed (middleAmount)

theorem storedRatioFolded_middle (base tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (b : ℕ) (hb1 : 1 ≤ b) (hb5 : b ≤ 5) (i : Fin 3) :
    (storedRatioFolded base tags hits b i).1 =
      middleAmount (Event.width i) b
        (fun k x y z a c t => ((three sixBase).inputs 2).ordinary i (b-1) ⟨k,x,y,z,a,c,t⟩)
        (((three sixBase).inputs 2).wild i (b-1))
        (fun m => base i m) (fun m => tags i m) := by
  have h6 : b ≠ 6 := by omega
  rw [storedRatioFolded_amount base tags hits b hb1 (by omega) i]
  unfold middleAmount
  simp only [if_neg h6]
  congr 1
  funext k x y z a c t
  exact foldedSparse_stored base tags i (6-b) b false false ⟨k,x,y,z,a,c,t⟩

#print axioms storedRatioFolded_middle
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
