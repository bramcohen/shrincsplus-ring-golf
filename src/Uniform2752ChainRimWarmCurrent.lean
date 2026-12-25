import Uniform2754ChainRimWarmIdle
set_option autoImplicit false

/- 2,752 copy of `Temperature.Current` reduction (no numeral): `Current` holds iff the unit tables agree on
the non-live statuses. Body identical to Uniform2754ChainRimWarmCurrent (bramcohen/amine). It uses the same
namespace as that file, so it REPLACES it (do not merge both). Imports Uniform2754ChainRimWarmIdle, on main.
Still open: the hypothesis `h` (endUnits = Warm.units on non-live statuses) is not proved here. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Repeated
open scoped Classical
noncomputable section

theorem currentFalse (v : Status) (u : ℕ) :
    pairRate v u none none false = Warm.basicWeight v 1 false := by
  simp only [pairRate, Flex.basicWeight, Warm.basicWeight, Bool.false_eq_true, if_false]

theorem currentLive (v : Status) (u : ℕ) (live : v.live = true) :
    pairRate v u none none true = Warm.basicWeight v 1 true := by
  simp only [pairRate, Flex.basicWeight, Flex.assigned, Warm.basicWeight, Warm.assigned, live, if_true]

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

#print axioms currentOfUnits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
