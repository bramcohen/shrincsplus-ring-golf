import Uniform2754ChainRimWarmIdle
set_option autoImplicit false

/- Attempt at `Temperature.Current`. In the none/none case `pairRate` unfolds to the Flex `basicWeight`, which
is built from `Partial.density`, i.e. `endUnits`; the right side uses `Warm.basicWeight`, built from `Warm.units`.
The two agree for flag = false (both are 1) and for live statuses (both are 1); for a non-live status they agree
iff `endUnits v = Warm.units v`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Repeated
open scoped Classical
noncomputable section

theorem currentFalse (v : Status) (u : ℕ) :
    pairRate v u none none false = Warm.basicWeight v 1 false := by
  simp only [pairRate, Flex.basicWeight, Warm.basicWeight]

theorem currentLive (v : Status) (u : ℕ) (live : v.live = true) :
    pairRate v u none none true = Warm.basicWeight v 1 true := by
  simp only [pairRate, Flex.basicWeight, Flex.assigned, Warm.basicWeight, Warm.assigned, live, if_true]

/-- Current holds exactly when the two unit tables agree on the non-live statuses. -/
theorem currentOfUnits (h : ∀ v : Status, v.live = false → Partial.endUnits v = Warm.units v) : Current := by
  intro v u flag
  cases flag with
  | false => exact currentFalse v u
  | true =>
    by_cases live : v.live = true
    · exact currentLive v u live
    · have nl : v.live = false := by simpa using live
      simp only [pairRate, Flex.basicWeight, Flex.assigned, Warm.basicWeight, Warm.assigned, nl,
        Bool.false_eq_true, if_false, if_true, Partial.density, Warm.density, h v nl]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
