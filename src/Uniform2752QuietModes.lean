import Uniform2752QuietAssemble
import Uniform2752QuietRowBounds

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the quiet and pinned4 slot modes of `validWitnessV2` at `j = 11` as `Bounds` of the time-44
site distribution at the guard site `c = (fromRoute (coreWord k z)).site 44`.
Statement first.
`quiet_row`: from `QuietHistory k z 11 S`, `Bounds c (distribution (routeOf k) S M c) 0 (5 / 9984)` with
`M = 39/40 * (Event.width k - 1) * 2^44` (`quiet_bounds` with the card bound `quietHistoryCard_eleven_proved`).
`pinned_row`: from `Pinned4P k z 11 p S`, `Bounds c (distribution (routeOf k) S (2^40) c) 0 (1 / 2048)` (`pin_bounds`, with the common
site at time 4 read off `p` by `position`, and `pinned4Card`).
These are the rows that `moment_sum_le` consumes for the quiet and pinned4 slots.
The hypotheses are jointly satisfiable (for example a single off-root helper). -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths PhysicalRanks
open scoped Classical BigOperators NNRat
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8000
noncomputable section

theorem quiet_row (k : Fin 3) (z : Reentry.Core k) (S : Finset (Reentry.Core k))
    (hQ : QuietHistory k z 11 S) :
    Bounds ((fromRoute (Reentry.coreWord k z)).site 44)
      (distribution (Reentry.routeOf k) S
        (39 / 40 * ((Event.width k - 1 : ℕ) : ℚ) * 2 ^ 44) ((fromRoute (Reentry.coreWord k z)).site 44))
      0 (5 / 9984) := by
  have hcard := quietHistoryCard_eleven_proved k z S hQ
  have hc : (S.card : ℚ) ≤ 39 / 40 * ((Event.width k - 1 : ℕ) : ℚ) * 2 ^ 44 := by
    exact_mod_cast hcard
  refine Reentry.quiet_bounds k z S _ (fun x hx => (hQ.2.2 x hx).1) (fun x hx => ?_) hc
  exact (hQ.2.2 x hx).2.1

theorem pinned_row (k : Fin 3) (z : Reentry.Core k) (p : Reentry.Prefix4 k)
    (S : Finset (Reentry.Core k)) (hP : Pinned4P k z 11 p S) :
    Bounds ((fromRoute (Reentry.coreWord k z)).site 44)
      (distribution (Reentry.routeOf k) S ((2 : ℚ) ^ 40) ((fromRoute (Reentry.coreWord k z)).site 44))
      0 (1 / 2048) := by
  have hA := Reentry.canonical k
  have hcard := pinned4Card k z 11 S hP.1
  have hc : (S.card : ℚ) ≤ 2 ^ 40 := by exact_mod_cast hcard
  refine Reentry.pin_bounds (Reentry.routeOf k) S _ hP.1.2.1
    (((p.1.val * 2 ^ 4 + encode 4 p.2) % 2049)) (fun x hx => ?_) (fun x hx => ?_) hc
  · have h := position (Reentry.routeOf k x) 0 4
    obtain ⟨h1, h2⟩ := hP.2 x hx
    rw [zero_add] at h
    rw [h, h2, hA.1 x, h1]
  · exact (hP.1.2.2 x hx).2.1
#print axioms quiet_row
#print axioms pinned_row
end
end Uniform2754.ChainDetailed.Product
