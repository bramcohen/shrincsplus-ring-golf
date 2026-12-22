import Uniform2754LightTicketSupport
import Uniform2754LightTwoTagTable

/-! UNTESTED. The root needs sixteen fields per group whose final
tag is zero. Row one needs just eight additional fields per group. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Reuse
noncomputable section
set_option maxHeartbeats 3000000
namespace FitMenu

def sharedMenu (base : Menu) (slots extra : ℕ → ℕ) : Menu :=
  fun g j => if j < 4 ∨ (j-4)%4 = 0 then twoTagMenu base slots g j
    else extra (8*g+2*((j-4)/16)+(j-4)/4%4)

def checkExtra (p : Menu) (extra : ℕ → ℕ) : Bool :=
  (List.range 48).all fun n => extra n == p (n/8) (4+16*(n/2%4)+4*(n%2)+1)

theorem sharedMenu_root (base : Menu) (slots extra : ℕ → ℕ) :
    SameTwoTags (twoTagMenu base slots) (sharedMenu base slots extra) := by
  constructor
  · intro g _ j hj
    rw [sharedMenu, if_pos (Or.inl hj)]
  · intro g _ d _
    rw [sharedMenu, if_pos (Or.inr (show (4+4*d-4)%4 = 0 by omega))]

theorem sharedMenu_row {p base : Menu} {slots extra : ℕ → ℕ}
    (core : SameTwoTags p (twoTagMenu base slots))
    (more : checkExtra p extra = true) : SameTicketTags p (sharedMenu base slots extra) := by
  constructor
  · intro g hg j hj
    rw [sharedMenu, if_pos (Or.inl hj)]
    exact core.base g hg j hj
  · intro g hg d hd x hx y hy
    rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl
    · rw [show 4+16*d+4*x+0 = 4+4*(4*d+x) by omega]
      exact (core.hits g hg (4*d+x) (by omega)).trans
        ((sharedMenu_root base slots extra).hits g hg (4*d+x) (by omega))
    · simp only [checkExtra, List.all_eq_true, List.mem_range, beq_iff_eq] at more
      have h := more (8*g+2*d+x) (by omega)
      rw [show (8*g+2*d+x)/8=g by omega, show (8*g+2*d+x)/2%4=d by omega,
        show (8*g+2*d+x)%2=x by omega] at h
      rw [sharedMenu, if_neg (by omega), show (4+16*d+4*x+1-4)/16=d by omega,
        show (4+16*d+4*x+1-4)/4%4=x by omega]
      exact h.symm

#print axioms sharedMenu_row
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
