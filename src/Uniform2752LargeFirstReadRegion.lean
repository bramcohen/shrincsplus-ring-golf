import Uniform2752LargeFirstReadOffsets
import Uniform2752LargeFirstReadFootprint

/-! A specified guard occupies one of the six protected regions at date 44. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.UnionLaw
open Finset Contacts Donor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

open _root_.Short2755.Primary.RootGame.Alias29.PhysicalRanks (regions shifts)

theorem guard_region (w : Path) (z : Site) (d : Shift)
    (e : z - w.site 44 = 0 + siteOf d) : z ∈ regions (w.site 44) := by
  rw [zero_add,sub_eq_iff_eq_add,add_comm] at e
  refine mem_image.mpr ⟨siteOf d,?_,e.symm⟩
  have h := site_offset d
  simp only [shifts,mem_insert,mem_singleton,Fin.ext_iff]
  unfold guardOffset at h
  norm_num
  omega

#print axioms guard_region
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.UnionLaw
