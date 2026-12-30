import RetainEmptyRank2752
import Uniform2754ChainRadiusProofJointSparse
import Uniform2754LightMaskList

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option autoImplicit false
set_option exponentiation.threshold 65536

theorem emptyDirect (v : ℕ) (hv : v < 16) :
    directRank (2^500) 0 (LightMaskList.maskOf v) 0 0 0 = if v=15 then 2^500 else 0 := by
  have codes : ∀ w : Fin 16, maskSlot (LightMaskList.maskOf w.val) = w := by
    intro w
    have h : (fun i : Fin 4 => decide (i ∈ LightMaskList.maskOf w.val)) = maskFlags w := by
      funext i
      simp [LightMaskList.maskOf, maskFlags, xCode]
    rw [maskSlot, h]
    exact maskFlags.symm_apply_apply w
  rw [directRank, if_pos (by decide), Nat.add_zero, Nat.sub_zero,
    show maskSlot (LightMaskList.maskOf v) = ⟨v,hv⟩ from codes ⟨v,hv⟩]
  exact emptyRank HistU16B8N1.checked ⟨v,hv⟩

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal
