import Uniform2754LightTicketSupport

/-! UNTESTED. The two inherited tags each take a single bit. The
lookup is used only under the marked ticket support theorem. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Reuse
noncomputable section
set_option maxHeartbeats 3000000

def markedMenu (base : Menu) (data : ℕ → ℕ) : Menu :=
  fun g j =>
    let t := j-4
    if j < 4 then base g j else data (16*g + 4*(t/16) + 2*(t/4%4) + t%4)

def checkMarkedTags (p : Menu) (data : ℕ → ℕ) :=
  (List.range 96).all fun n =>
    data n == p (n/16) (4 + 16*(n/4%4) + 4*(n/2%2) + n%2)

theorem markedMenu_same (p base : Menu) (data : ℕ → ℕ)
    (low : ∀ g < 6, ∀ j < 4, p g j = base g j)
    (ok : checkMarkedTags p data = true) : SameTicketTags p (markedMenu base data) := by
  constructor
  · intro g hg j hj
    simp only [markedMenu, if_pos hj, low g hg j hj]
  · intro g hg d hd x hx y hy
    simp only [checkMarkedTags, List.all_eq_true, List.mem_range, beq_iff_eq] at ok
    let n := 16*g+4*d+2*x+y
    have h := ok n (by unfold n; omega)
    rw [show n/16=g by unfold n; omega, show n/4%4=d by unfold n; omega,
      show n/2%2=x by unfold n; omega, show n%2=y by unfold n; omega] at h
    simp only [markedMenu, if_neg (show ¬ 4+16*d+4*x+y < 4 by omega),
      show (4+16*d+4*x+y-4)/16=d by omega, show (4+16*d+4*x+y-4)/4%4=x by omega,
      show (4+16*d+4*x+y-4)%4=y by omega]
    exact h.symm

#print axioms markedMenu_same
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
