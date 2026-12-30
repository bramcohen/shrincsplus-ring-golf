import Uniform2752RetainedWirePhysical
import Uniform2752RetainedWords

/-! Convert the three numerical inputs to both retained row bounds.
The word and physical inputs use the same recorded rates on both ranges. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
open Finset Contacts Batch MiddleBand
open _root_.Short2755.Primary.RootGame.Alias29.Paths
open FirstCover.Tariff.Board
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

structure Tables : Prop where
  front : ∀ e j b, e ∈ MiddleBand.endpoints false (FirstCover.fourth 1 29) →
    j < 36 → FirstCover.supported 1 j b → frontCheck e j b
  middle : ∀ e j b, e ∈ MiddleBand.endpoints false (FirstCover.fourth 1 29) →
    j < 36 → FirstCover.supported 1 j b → ∀ s, j < s → s < 36 → Selection e j b s
  transport : ∀ e j b, e ∈ MiddleBand.endpoints false (FirstCover.fourth 1 29) →
    j < 36 → FirstCover.supported 1 j b → TransportSpec e j b

theorem early_of_tables (h : Tables) :
    FirstCover.Quoted 1 29 (range 26) firstRate (Compact.amount 1 29 Compact.early) := by
  refine early_quote firstRate (fun _ _ s hs _ => words_complete s hs) ?_
  intro e he j hj b hb
  have lt : j < 36 := (mem_range.mp hj).trans (by decide)
  exact Concrete.physical_of_tables e j b he lt hb (h.front e j b he lt hb)
    (h.middle e j b he lt hb) (h.transport e j b he lt hb)

theorem middle_of_tables (h : Tables) :
    FirstCover.Quoted 1 29 (Ico 26 36) firstRate (Compact.amount 1 29 Compact.middle) := by
  refine middle_quote firstRate (fun _ _ s hs _ => words_complete s hs) ?_
  intro e he j hj b hb
  have lt := (mem_Ico.mp hj).2
  exact Concrete.physical_of_tables e j b he lt hb (h.front e j b he lt hb)
    (h.middle e j b he lt hb) (h.transport e j b he lt hb)

theorem first_bound_of_tables (h : Tables) :
    W 1 29 * ((∑ j ∈ range 26, prob 29 (fun a r =>
      deepAt j 1 29 a r ∧ MiddleBand.allowed (MiddleBand.physical 1 29) a r)) + spillS (Event.width 1) 29) ≤
        firstPrice 1 29 :=
  Compact.first_bound (early_of_tables h)

theorem middle_bound_of_tables (h : Tables) :
    W 1 29 * (∑ j ∈ Ico 26 36, prob 29 (fun a r =>
      deepAt j 1 29 a r ∧ MiddleBand.allowed (MiddleBand.physical 1 29) a r)) ≤ midPrice 1 29 :=
  Compact.middle_bound (middle_of_tables h)

#print axioms early_of_tables
#print axioms middle_of_tables
#print axioms first_bound_of_tables
#print axioms middle_bound_of_tables
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
