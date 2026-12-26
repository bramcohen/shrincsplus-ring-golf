import Uniform2752FinalPWindow
import Uniform2752FinalPJoinedOffset
import Uniform2752FinalPFundedOffset

/-! Statement and proofs; built by the lead before landing.

Module 4 (last) of the window-twin chain. NO old counterpart exists: the offset design is new. ADAPTED from the landed
`Draw2754P.Window.bound` (Uniform2752FinalPWindow.lean), which is the scan-point twin of Uniform2754FinalWindow.lean:15-43.
Namespace `Short2755.Primary.RootGame.Alias29.Draw2754P`, scan point `P : DigestP.Point` (`P.K = 29*P.h`).

* The structure `Window P B I K q p` already carries every field the offset bound needs (trial, row, rate, entry, edge, x, nn, ν, m,
  g, localLaw, c, big, carry, ordinary, y, large, e, hdr, point, early, pay), so it is reused unchanged: NO `WindowOff` is defined.
* `Window.boundOff` is the twin of `Window.bound`: extra data `D F : Row → ℚ`, `L cap heavy lin : ℚ`; `hv : FundedOff.ValidAtOff P D F L cap heavy lin`
  replaces `hv : Funded.ValidAt P cap heavy lin`; new per-window hypotheses `hdPos : 0 < D u.row`, `hdb : D u.row ≤ cutoff P`,
  `hf0 : 0 ≤ F u.row`, `hF' : (1 - F u.row)*ev(bill (cutoff P) (liftScore u.x P))/2^127 ≤ ev(Moment.rest (cutoff P) (liftScore u.x P))`
  (at the tape law) and `billL : ratio P*u.g.sumFee Load.directFee ≤ L/10^6`. The hypotheses `low`, `total`, `hd`, `mean`, `regular`,
  `high`, `hF`, `R0` are those of `Window.bound`, unchanged. Conclusion unchanged: `p ≤ allowanceAt q`.
* Proof: the window-level fact `ev mx ≤ Alt131.c + availableOff P (D u.row) (F u.row) L cap heavy lin u.row u.rate/2^127` comes from
  `joinedOffset` (Uniform2752FinalPJoinedOffset), whose conclusion stops there; it is fed as `mean` to
  `CellChoice.PrefixP.funded2754Off` (Uniform2752FinalPFundedOffset) with `u.entry low u.edge u.early p u.pay`, giving
  `loaded q p ≤ q*(1/2^127)`, and `ceilingIff` turns that into `p ≤ allowanceAt q` exactly as in `Window.bound`.
  `funded2754Off` is the step that `fromDraws` took with `funded2754`, now with `availableOff`.

Constants that became functions of `P`: as in `Window.bound` (`ratio P`, `cutoff P`, `liftScore x P`, `readHeader P`, `conditionalDraw P`).
Literals unchanged: `380688`, `2^40`, `2^127`, `10^6`, `2/10^16`, `512`, `Alt131.c`, the nine rows; `cap heavy lin` stay parameters.

Named hypotheses and 5713 status (none is acceptance-interval item 1 or 15):
(a) `total`, `hd`, `mean`, `regular`, `high`, `low`, `R0` as in `Window.bound`; `billL` follows from the table bill of `reprice`-type facts;
(b) data supplied by the consumer: `D`, `F`, `L`, `hdPos`, `hf0`;
(c) open at K = 5713, no existing lemma proves them: `hv` (numeric nine-row check on `availableOff`, needs the kernel check at the
auditor's offsets), `hdb` and `hF'` (per-window measure inequalities), and the header forecast `hF`.

Joint satisfiability: `D w = cutoff P`, `F w = 0`, `L = 10^6*(ratio P*u.g.sumFee Load.directFee)` give `availableOff = available`
and make `hdb`, `hdPos` (as `0 < cutoff P`), `hf0`, `billL` hold, `hF'` is then `0 ≤ ev(Moment.rest ..)`, and `hv` is then `Funded.ValidAt P cap heavy lin`,
which holds at K = 4379 with `cap = 22451`, `heavy = 3200`, `lin = 40000` (old `Funded.valid`); the rest are the hypotheses of `Window.bound`. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch Reentry
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 100000
open CellChoice.Build
open scoped ENNReal

theorem Window.boundOff {B I K : Type} [Fintype B] [Fintype I] [Fintype K] {q : ℕ} {p : ℚ}
    (P : _root_.Alias29.U2754.DigestP.Point) (D F : Row → ℚ) (L cap heavy lin R : ℚ)
    (hv : FundedOff.ValidAtOff P D F L cap heavy lin) (R0 : 0 ≤ R)
    (u : Window P B I K q p) (low : 380688 ≤ q) {a d : ℚ} (total : a+d ≤ cap) (hd : d ≤ heavy)
    (hdPos : 0 < D u.row) (hdb : D u.row ≤ cutoff P) (hf0 : 0 ≤ F u.row)
    (hF' : (1 - F u.row)*(u.trial.tape.ev (bill (cutoff P) (liftScore u.x P)))/2^127 ≤
      u.trial.tape.ev (Moment.rest (cutoff P) (liftScore u.x P)))
    (mean : ratio P*u.g.sumFee Load.linearFee ≤ lin/10^6)
    (regular : ratio P*u.g.sumFee Load.directFee + R ≤ a/10^6)
    (billL : ratio P*u.g.sumFee Load.directFee ≤ L/10^6)
    (high : ratio P*(u.c.pooledCost + 2/10^16) ≤ d/10^6)
    (hF : ∀ y' : Place → I → ℚ, (∀ j, u.trial.tape.ev (y' j) ≤ u.ν.ev fun k =>
        batch (conditionalDraw P (u.m k) (u.carry k)) (readHeader P (u.m k) j)
          (2^40+u.row.cap) (fun _ => 0) default) → u.trial.tape.ev (sumAt y') ≤ R) :
    p ≤ allowanceAt q := by
  rw [allowanceAt,if_pos (by omega : 100 ≤ q)]
  exact (ceilingIff _ _).mpr (CellChoice.PrefixP.funded2754Off P D F L cap heavy lin hv u.trial u.row u.rate
    u.entry low u.edge
    (joinedOffset P cap heavy lin (D u.row) (F u.row) L R R0 u.trial u.entry low u.edge u.x total hd hdPos hdb hf0 hF'
      u.nn u.ν u.m u.g u.localLaw u.carry u.ordinary mean regular billL u.c high u.big u.y u.large u.e hF u.hdr u.point
      u.early p u.pay)
    u.early p u.pay)

#print axioms Window.boundOff
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
