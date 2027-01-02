import RetainedFront612Ready2752
import Uniform2752RetainedWireBounds
import Uniform2752RetainedSelectionAll
import Uniform2752RetainedTransportAll

/-! Assemble `Recorded.Tables` and both unconditional `(1, 29)` row bounds on Route `S2`
(`RetainedTablesFront2752` §4.2). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
open Finset Contacts Batch MiddleBand
open _root_.Short2755.Primary.RootGame.Alias29.Paths
open FirstCover.Tariff.Board
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem front_all (e j : ℕ) (b : Bool)
    (he : e ∈ MiddleBand.endpoints false (FirstCover.fourth 1 29))
    (hj : j < 36) (hb : FirstCover.supported 1 j b) :
    frontCheck e j b :=
  fun i => Uniform2752RetainedFrontSieve.Ready2752.RetainedFront612.checked e j b he hj hb i

theorem tables_all : Tables where
  front := front_all
  middle := fun e j b he hj hb s hjs hs => selection_all e he j hj b hb s hjs hs
  transport := fun e j b he hj hb => transportSpec_all e he j hj b hb

theorem first_retained_1_29 :
    W 1 29 * ((∑ j ∈ range 26, prob 29 (fun a r =>
      deepAt j 1 29 a r ∧ MiddleBand.allowed (MiddleBand.physical 1 29) a r)) + spillS (Event.width 1) 29) ≤
        firstPrice 1 29 :=
  first_bound_of_tables tables_all

theorem middle_retained_1_29 :
    W 1 29 * (∑ j ∈ Ico 26 36, prob 29 (fun a r =>
      deepAt j 1 29 a r ∧ MiddleBand.allowed (MiddleBand.physical 1 29) a r)) ≤ midPrice 1 29 :=
  middle_bound_of_tables tables_all

#print axioms front_all
#print axioms tables_all
#print axioms first_retained_1_29
#print axioms middle_retained_1_29

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
