import Uniform2754LightMarkedCaps
import Uniform2754LightCapAdvance

/-! UNTESTED. The predecessor may be a loose upper bound. Only the
96 visible fields of the next menu have to be validated. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3200000
namespace FitMenu

theorem advance_ticket_upper (u b q : ℕ) (base p upper : Menu) (data : ℕ → ℕ)
    (le : ∀ g j, p g j ≤ upper g j)
    (ok : checkMarkedCaps q (1000 * advanceUnit u b q 1) base
      (fun h w => 999 * sparsePass u b q upper h true w) data = true) :
    TicketUpper (advanceMenu u b q base p) (markedMenu base data) := by
  have mono := advance_mono u b q base p upper le
  simp only [sparsePass_stage] at ok
  have cap : TicketUpper (advanceMenu u b q base upper) (markedMenu base data) :=
    markedCaps_upper _ _ _ _ _ ok
  exact ⟨fun g hg j hj => (mono g j).trans (cap.base g hg j hj),
    fun g hg d hd x hx y hy =>
      (mono g _).trans (cap.hits g hg d hd x hx y hy)⟩

theorem chain_ticket_upper (u q : ℕ) (base : ℕ → Menu) (L : Bool → Window → ℕ)
    (m : ℕ) (upper : Menu) (data : ℕ → ℕ)
    (le : ∀ g j, chain u q base L m g j ≤ upper g j)
    (ok : checkMarkedCaps q (1000 * advanceUnit u (7-(m+1)) q 1) (base (m+1))
      (fun h w => 999 * sparsePass u (7-(m+1)) q upper h true w) data = true) :
    TicketUpper (chain u q base L (m+1)) (markedMenu (base (m+1)) data) := by
  rw [← advanceMenu_eq]
  exact advance_ticket_upper _ _ _ _ _ upper data le ok

#print axioms chain_ticket_upper
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
