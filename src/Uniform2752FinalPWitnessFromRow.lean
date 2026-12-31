import Uniform2752FinalPFixedRow
import Uniform2752FinalPWitnessPinned

/-!
Statement and proofs; built by the lead before landing.

Statement first. The index types do depend on `k`: in `fixedRow` the window is `Draw2754P.Window P Whole Ix K q p` with `Ix = Space G adv q (2^40) w`
(depends on the spec law `ν`, the specs `u`, the adversaries `adv`, `q` and the row `w`) and `J = K` the key type of the sub-key law `ν`; these are chosen per
outer key `k`. The `window` field of `WitnessPinned` quantifies `I J` once for all `k` (they are structure parameters), so it cannot be produced from per-key
data. Proposed sigma form, below: `WitnessPinnedS`, the same structure with the window field `∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) p, ...` per key,
and `witnessedPinnedS`, `witnessedPinned` with `hF` quantified over all `I J`. (`hF` for all `I J` is the same checked statement, since it only mentions the window.)

* `rowWindow` : the box of `fixedRow` as a definition (hypotheses `hE hK L`, `ν u adv q w`, `h : (w,r) ∈ AllRows.rows`, `low`, `edge`, `hw`, `hi` as in `fixedRow`):
  `Draw2754P.Window P Whole (Space G adv q (2^40) w) K q (Stopped.splitBill ν G adv q (2^40) w)`.
* `rowWindow_pinned : Pinned (rowWindow ..)` by `⟨rfl, rfl⟩` (the fields `g := actualGrid`, `c := actualHeavy`).
* `windowField_of_rows` : from per-key data (a finite sub-key type `J`, message type `Msg`, law `ν`, specs `u`, adversaries `adv`, a row `(w,r) ∈ AllRows.rows`
  with `edge`, `hw`, `hi`, and the named PRICE LINK `pay k <= Stopped.splitRisk ν G adv (Q-2)`, the posted risk of Alias29ColumnStopped 39-41)
  for every `k` with `strong (fail k)` and `380688 <= Q-2`, produce the window field of `WitnessPinnedS`, with `p := splitBill ν G adv (Q-2) (2^40) w` and
  `pay k <= ofReal p` from the link and `Stopped.split_le` (`permitted`: `L = 2^40`).
The price link stays a hypothesis, inside the per-key data. Where `pay` is fixed is not decided here: it enters only through the link.

Adapted from Uniform2752FinalPFixedRow (`fixedRow` 83-97: the box) and Uniform2752FinalPWitnessPinned (`WitnessPinned`, `witnessedPinned`);
changes: the box is a definition, `I J` become per-key existentials, `hF` is quantified over all `I J`.
Hypotheses and status: `hE` (b), `hK` (b), `L` (c: the ledger of `fixedRow`), per-key data (c: the producer's obligations), as in `fixedRow`.
Joint satisfiability: `rowWindow` exists whenever `fixedRow`'s hypotheses hold; nothing is claimed that they do.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct Reentry Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754P.Interval

section row
variable (P : _root_.Alias29.U2754.DigestP.Point)
variable {K Msg : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
    (ν : Law K) (u : K → Spec P) (adv : K → Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "G" => (fun k => Spec.game (u k))
local notation "M" => (fun k => Spec.m (u k))
local notation "T" => (fun k => Wide.Scan2754P.Input.t (Spec.toInput (u k)))
local notation "Ix" => Space G adv q (2^40) w
local notation "Tr" => trial ν G adv q (2^40) w


end row

variable {K : Type} (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)




end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
