import Uniform2754LightTicketPrice

/-! UNTESTED. Only two values per inherited tag occur in a prefix.
The newly introduced hit still ranges over all four values. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired Reuse
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

structure SameTicketTags (p r : Menu) : Prop where
  base : ∀ g < 6, ∀ j < 4, p g j = r g j
  hits : ∀ g < 6, ∀ d < 4, ∀ x < 2, ∀ y < 2,
    p g (4+16*d+4*x+y) = r g (4+16*d+4*x+y)

theorem SameTicketTags.price {p r : Menu} (eq : SameTicketTags p r)
    (u b q : ℕ) (w : Window) (tx : w.tx < 2) (ty : w.ty < 2) :
    ticketPrice u b q p w = ticketPrice u b q r w := by
  rw [ticketPrice_eq, ticketPrice_eq]
  unfold recordPrice
  refine sum_congr rfl fun n _ => ?_
  unfold recordPriceRow
  split
  · congr 1
    refine sum_congr rfl fun e _ => ?_
    congr 1
    refine sum_congr rfl fun g hg => sum_congr rfl fun d hd => ?_
    have bg := eq.base g (mem_range.mp hg)
    have hit := eq.hits g (mem_range.mp hg) d (mem_range.mp hd) w.tx tx
      (if min w.y (q-w.k-w.x-n) = 0 then 0 else w.ty) (by split <;> omega)
    simp only [recordFactor, recordKernel, hit, bg 0 (by decide), bg 1 (by decide),
      bg 2 (by decide), bg 3 (by decide)]
  · rfl

#print axioms SameTicketTags.price
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
