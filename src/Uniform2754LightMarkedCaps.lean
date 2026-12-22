import Uniform2754LightTicketUpper
import Uniform2754LightTicketTable
import Uniform2754LightCapField

/-! UNTESTED. Each field check uses one bit per legal window and
the table can overpay any marked hit. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Reuse
noncomputable section
set_option maxHeartbeats 3200000
namespace FitMenu

def checkMarkedCaps (q D : ℕ) (base : Menu) (f : Bool → Window → ℕ) (data : ℕ → ℕ) :=
  (List.range 96).all fun n =>
    checkFieldCap q D base f (n/16) (16*(n/4%4)+4*(n/2%2)+n%2) (data n)

theorem markedCaps_upper (q D : ℕ) (base : Menu) (f : Bool → Window → ℕ) (data : ℕ → ℕ)
    (ok : checkMarkedCaps q D base f data = true) :
    TicketUpper (fit q D base f) (markedMenu base data) := by
  constructor
  · intro g _ j hj
    simp only [fit, markedMenu, if_pos hj, le_refl]
  · intro g hg d hd x hx y hy
    simp only [checkMarkedCaps, List.all_eq_true, List.mem_range] at ok
    let n := 16*g+4*d+2*x+y
    have h := ok n (by unfold n; omega)
    rw [show n/16=g by unfold n; omega, show n/4%4=d by unfold n; omega,
      show n/2%2=x by unfold n; omega, show n%2=y by unfold n; omega,
      checkFieldCap_iff _ _ _ _ g (16*d+4*x+y) _ hg (by omega)] at h
    simp only [markedMenu, if_neg (show ¬ 4+16*d+4*x+y < 4 by omega),
      show (4+16*d+4*x+y-4)/16=d by omega, show (4+16*d+4*x+y-4)/4%4=x by omega,
      show (4+16*d+4*x+y-4)%4=y by omega]
    rw [show 4+16*d+4*x+y=4+(16*d+4*x+y) by omega]
    exact h

#print axioms markedCaps_upper
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
