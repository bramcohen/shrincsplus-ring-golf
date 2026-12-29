import Uniform2752LargeSweepAssembly
import Uniform2752LargeSweepProfileCap

set_option autoImplicit false
set_option maxRecDepth 12000
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset Contacts Paths Batch MiddleBand
open _root_.Alias29.Digest (Ticket)
open _root_.Uniform2752.Spill (hits)
open scoped Classical
noncomputable section
attribute [local irreducible] Finset.univ

variable {X : Type}

def wordSchedule (k : Fin 3) (w : ℕ → Fin 11 → Words X) (g : ℕ → Fin 30 → ℚ) :
    Schedule where
  terminal := g
  block e b := (w e b).block k b

/-- Reduce a live sweep row to a fixed-count contact estimate and a
directed evaluation. The contact estimate fixes all eleven arrival counts. -/
theorem sweep_of_words (k : Fin 3) (q : ℕ) (lo : 46 ≤ q) (hi : q < edgeCut k)
    (w : ℕ → Fin 11 → Words X) (g : ℕ → Fin 30 → ℚ)
    (contact : ∀ e ∈ MiddleBand.endpoints true true, ∀ h : History,
      accepts (preceding e) e (decide (e = 1)) h.2 → ∀ y, validProfile k h y →
      prob q (fun a r => ((Event.regular k a r ∧ MiddleBand.atPeak k true true e a r) ∧
        encode k a r = h) ∧ arrivalCode k a r = y) ≤
        startMass k q h.1 * (g e (h.2 10).1 *
          ∏ b, (w e b).entry (previousCount h b) (h.2 b).1 (y b)))
    (evalBound : (∑ e ∈ MiddleBand.endpoints true true, (wordSchedule k w g).directedCost k q e)
      ≤ 1001 / 1000 * ninePrice k q) :
    W k q * (MiddleBand.sweepCharge k q + prob q (fun a r =>
      Event.regular k a r ∧ MiddleBand.sweepAllowed (MiddleBand.physical k q) a r))
        ≤ sweepTicks k q := by
  refine sweep_of_products k q lo hi (wordSchedule k w g) ?_ evalBound
  intro e he h ok
  refine profile_cap k (w e) (g e) h
    (fun a r => Event.regular k a r ∧ MiddleBand.atPeak k true true e a r) ?_ (contact e he h ok)
  exact fun _ _ z => z.2.1

#print axioms sweep_of_words
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
