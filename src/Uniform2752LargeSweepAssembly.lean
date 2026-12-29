import Uniform2752LargeSweepProducts
import Uniform2752LargeSweepNine

set_option autoImplicit false
set_option maxRecDepth 12000
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

/-- Only accepted histories need a physical estimate. Directed evaluation
may use the full certified relative tolerance on the nine-bracket price. -/
theorem sweep_of_products (k : Fin 3) (q : ℕ) (lo : 46 ≤ q) (hi : q < edgeCut k)
    (s : Schedule)
    (cap : ∀ e ∈ MiddleBand.endpoints true true, ∀ h : History,
      accepts (preceding e) e (decide (e = 1)) h.2 →
      prob q (fun a r =>
        (Event.regular k a r ∧ MiddleBand.atPeak k true true e a r) ∧ encode k a r = h)
          ≤ startMass k q h.1 * productMass (s.terminal e) (s.block e) h.1 h.2)
    (evalBound : (∑ e ∈ MiddleBand.endpoints true true, s.directedCost k q e)
      ≤ 1001 / 1000 * ninePrice k q) :
    W k q * (MiddleBand.sweepCharge k q + prob q (fun a r =>
      Event.regular k a r ∧ MiddleBand.sweepAllowed (MiddleBand.physical k q) a r))
        ≤ sweepTicks k q := by
  refine sweep_of_schedule k q lo hi s ?_ (evalBound.trans (nine_room k q lo hi))
  intro e he
  exact cover_of_products k s e (encode k) _ (fun a r h => accepted k a r he h.2) (cap e he)

#print axioms sweep_of_products
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
