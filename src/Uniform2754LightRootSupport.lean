import Uniform2754LightTicketPrice

/-! UNTESTED. At each root origin the two older occupancy counts and
their tags vanish. Only the current hit varies within a group. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired Reuse
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

theorem ticketRoot_support (u q : ℕ) (p r : Menu)
    (base : ∀ g < 6, ∀ j < 2, p g j = r g j)
    (tags : ∀ g < 6, ∀ d < 4, p g (4+16*d) = r g (4+16*d)) :
    ticketRoot u q p = ticketRoot u q r := by
  rw [ticketRoot_eq, ticketRoot_eq]
  unfold rootNumerator
  refine sum_congr rfl fun l _ => ?_
  apply congrArg (fun z : ℕ => q.choose l * ((u-1)^(q-l) * z))
  unfold recordPrice
  refine sum_congr rfl fun n _ => ?_
  unfold recordPriceRow
  split
  · congr 1
    refine sum_congr rfl fun e _ => ?_
    congr 1
    refine sum_congr rfl fun g hg => sum_congr rfl fun d hd => ?_
    have bg := base g (mem_range.mp hg)
    have hit := tags g (mem_range.mp hg) d (mem_range.mp hd)
    have factor : recordFactor p q (Paired.Duty.start (Reuse.origin l)) n g d =
        recordFactor r q (Paired.Duty.start (Reuse.origin l)) n g d := by
      simp [recordFactor, Paired.Duty.start, Reuse.origin, hit]
    rw [factor]
    simp only [recordKernel, bg 0 (by decide), bg 1 (by decide)]
  · rfl

#print axioms ticketRoot_support
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
