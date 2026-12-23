import Uniform2754LightTicketProjection
import Uniform2754LightMenuBill

/-! UNTESTED. Restrict the minimum to the original menu and a proposed
upper table. The marked prefix cannot observe the resulting changes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000

structure TicketUpper (p r : Menu) : Prop where
  base : ∀ g < 6, ∀ j < 4, p g j ≤ r g j
  hits : ∀ g < 6, ∀ d < 4, ∀ x < 2, ∀ y < 2,
    p g (4+16*d+4*x+y) ≤ r g (4+16*d+4*x+y)

theorem TicketUpper.amount {p r : Menu} (le : TicketUpper p r)
    (u b q : ℕ) (ordinary : Window → ℕ) (wild : ℕ → ℕ) :
    prefixAmount q ordinary wild (ticketPrice u b q p) ≤
      prefixAmount q ordinary wild (ticketPrice u b q r) := by
  let small : Menu := fun g j => min (p g j) (r g j)
  have same : SameTicketTags p small := by
    constructor
    · exact fun g hg j hj => (min_eq_left (le.base g hg j hj)).symm
    · exact fun g hg d hd x hx y hy => (min_eq_left (le.hits g hg d hd x hx y hy)).symm
  rw [same.amount u b q ordinary wild]
  have upper : ∀ g j, small g j ≤ r g j := fun _ _ => min_le_right _ _
  exact FitMenu.prefix_mono q ordinary wild (FitMenu.ticket_mono upper u b q)

theorem TicketInputs.bill_le_ticketUpper (A : TicketInputs) (t : Fin 28)
    (b : ℕ) (lo : 0 < b) (hi : b < 7) (i : Fin 3) (r : Menu)
    (le : TicketUpper (A.menus i (6-b)) r) :
    (A.bill t b i.val).2 ≤
      (({ A with menus := fun _ _ => r } : TicketInputs).bill t b i.val).2 := by
  simp only [TicketInputs.bill, autoBill]
  apply FitMenu.unit_mono
  simp only [TicketInputs.ratio, dif_pos i.isLt, ticketRatio, if_neg (show b ≠ 7 by omega),
    if_neg (show b ≠ 0 by omega)]
  exact ⟨le.amount _ _ _ _ _, trivial⟩

#print axioms TicketInputs.bill_le_ticketUpper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
