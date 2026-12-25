import Uniform2752LightInteriorSixBridge
import Uniform2752LightFoldedStored

/-! UNTESTED. One statement for the six positive stored amounts of load three. For `1 ≤ b ≤ 6` the first
component of `storedRatioFolded base tags hits b i` is `sixAmount 3` of the ordinary and wild counts at age
`b-1`, with fee `foldedSparse` at the stored menu for `b < 6` and the width-free `interiorSix` for `b = 6`.
No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

open _root_.Uniform2754.LightInteriorSix (interiorSix)

theorem storedRatioFolded_amount (base tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (b : ℕ) (hb1 : 1 ≤ b) (hb6 : b ≤ 6) (i : Fin 3) :
    (storedRatioFolded base tags hits b i).1 =
      _root_.Uniform2754.LightSixAmount.sixAmount 3
        (fun k x y z a c t => ((three sixBase).inputs 2).ordinary i (b-1) ⟨k,x,y,z,a,c,t⟩)
        (((three sixBase).inputs 2).wild i (b-1))
        (fun k x y z a c t => if b = 6 then interiorSix k x y z c t else
          FitMenu.foldedSparse (Event.width i) b 3 (threeStored base tags i (6-b)) false false
            ⟨k,x,y,z,a,c,t⟩) := by
  by_cases h6 : b = 6
  · subst h6
    rw [storedRatioFolded_six_fst base tags hits i
      (fun k x y z a c t => interiorSix k x y z c t)
      (fun k x y z a c t => (interiorSix_eq (Event.width i) ⟨k,x,y,z,a,c,t⟩))]
    simp
  · have h0 : b ≠ 0 := by omega
    unfold storedRatioFolded
    simp only [if_neg h0, if_neg h6]
    unfold middleChargeFolded
    dsimp only
    rw [prefixAmount_eq_six]
    simp only [if_neg h6]

#print axioms storedRatioFolded_amount
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
