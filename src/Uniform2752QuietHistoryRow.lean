import Uniform2752QuietModes
import Uniform2754ChainHistoryGuard
import Alias29ContactsPairTail

/-! Statement and proofs; built by the lead before landing.

Adapted from `Uniform2754ChainHistoryGuard.tightLaw` (used at its own types); changes: stated for the witness data of
`validWitnessV2` (core family `routeOf k`, key `Prod.fst`, guard word `coreWord k z`), with the width and start-site side conditions
discharged from `canonical`, so the history slots give the same `Bounds` rows as `quiet_row` and `pinned_row`.
Statement first. For `z : Core k`, `S : Finset (Core k)`, an ordinary status `g` (`ordinary g`) and
`Paired.History (routeOf k) Prod.fst (fromRoute (coreWord k z)) S 11 M g`:
`history_row`: `Bounds c (distribution (routeOf k) S M c) (targetMass (kind 11 g)) (tightEdge (kind 11 g) / 2048)` at
`c = (fromRoute (coreWord k z)).site 44`; `history_card`: `(S.card : ℚ) ≤ M`.
The hypotheses are jointly satisfiable (for example `g = .centered` and `S` a sparse single helper). -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths PhysicalRanks
open scoped Classical BigOperators NNRat
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8000
noncomputable section

theorem width_cases (k : Fin 3) : Width (Event.width k) := by
  fin_cases k <;> first
    | simp [Width, Event.width]
    | (left; rfl)
    | (right; left; rfl)
    | (right; right; rfl)

theorem start_lt (k : Fin 3) (z : Reentry.Core k) :
    ((fromRoute (Reentry.coreWord k z)).site 0).val < Event.width k := by
  have hA := Reentry.canonical k
  have hw : ((fromRoute (Reentry.coreWord k z)).site 0).val = z.1.val := hA.1 z
  rw [hw]
  exact z.1.isLt

theorem history_row (k : Fin 3) (z : Reentry.Core k) (S : Finset (Reentry.Core k))
    (g : Paired.Status) (hg : Paired.ChainHistory.ordinary g) (M : ℚ)
    (hH : Paired.History (Reentry.routeOf k) Prod.fst (fromRoute (Reentry.coreWord k z)) S 11 M g) :
    Bounds ((fromRoute (Reentry.coreWord k z)).site 44)
      (distribution (Reentry.routeOf k) S M ((fromRoute (Reentry.coreWord k z)).site 44))
      (Paired.ChainHistory.targetMass (Paired.ChainHistory.kind 11 g))
      (Paired.ChainHistory.tightEdge (Paired.ChainHistory.kind 11 g) / 2048) :=
  Paired.ChainHistory.tightLaw (width_cases k) (start_lt k z) hH hg

theorem history_card (k : Fin 3) (z : Reentry.Core k) (S : Finset (Reentry.Core k))
    (g : Paired.Status) (M : ℚ)
    (hH : Paired.History (Reentry.routeOf k) Prod.fst (fromRoute (Reentry.coreWord k z)) S 11 M g) :
    (S.card : ℚ) ≤ M :=
  Paired.totalHistory (width_cases k) (start_lt k z) hH

#print axioms history_row
#print axioms history_card
end
end Uniform2754.ChainDetailed.Product
