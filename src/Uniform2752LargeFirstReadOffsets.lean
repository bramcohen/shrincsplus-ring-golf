import Uniform2752LargeFirstReadGuardPlan
import Uniform2752LargeFirstMarkerGuard
import Uniform2752LargeFirstGuardGroups

/-! Use the same residue for the guard geometry and for the
six-shift witness selected by the column bound. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.UnionLaw
open Finset Contacts Donor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem site_offset (d : Shift) : guardOffset (siteOf d).val := by
  have h := d.property
  simp only [Witness.offsets,mem_insert,mem_singleton] at h
  unfold guardOffset siteOf
  dsimp only
  omega

theorem guard_add (w : Path) (z : Site) (d : Shift)
    (e : z - w.site 44 = 0 + siteOf d) :
    z.val = ((w.site 44).val + (siteOf d).val) % 2049 := by
  rw [zero_add,sub_eq_iff_eq_add,add_comm] at e
  rw [e]
  rfl

theorem guard_distant (w : Path) (z : Site) (d : Shift)
    (e : z - w.site 44 = 0 + siteOf d) : distant w 44 z.val := by
  have h := site_offset d
  unfold guardOffset at h
  exact ⟨(siteOf d).val,by omega,by omega,
    (Nat.mod_eq_of_lt z.isLt).trans (guard_add w z d e)⟩

theorem guard_residue (w : Path) (z : Site) (d : Shift)
    (e : z - w.site 44 = 0 + siteOf d) :
    BoundaryFrame.residue w 44 z ∈ Witness.offsets := by
  have h := site_offset d
  have eq := guard_add w z d e
  unfold guardOffset at h
  simp only [BoundaryFrame.residue,Witness.offsets,mem_insert,mem_singleton]
  omega

#print axioms guard_distant
#print axioms guard_residue
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.UnionLaw
