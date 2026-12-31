import Alias29ExternalFees
import Alias29Physical
import Uniform2752FinalPFunded
import Uniform2752FinalPFundedOffset
import Uniform2752FinalPWindow
import Uniform2752FinalPWindowOffset
import Uniform2752FinalPWindowSched
import Uniform2754DrawPReplay
import Uniform2754HeaderPForecast
import Uniform2754HeaderPScale
import Uniform2752FinalPJoinedOffsetAdd

/-! Statement and proofs; built by the lead before landing.

Module 4 of the additive chain. ADAPTED from `Window.boundOff` (Uniform2752FinalPWindowBoundOffset.lean, on main), calling
`joinedOffsetAdd` (Uniform2752FinalPJoinedOffsetAdd.lean) where the old proof called `joinedOffset`. Namespace
`Short2755.Primary.RootGame.Alias29.Draw2754P`, scan point `P : DigestP.Point` (`P.K = 29*P.h`).

Changes against `Window.boundOff`: the structure `Window P B I K q p` and `FundedOff.ValidAtOff P D F L cap heavy lin` are reused
unchanged (`D F : Row -> Q` stay per-row data; `F u.row` is the scalar passed as `F`, `D u.row` as `dOff`). The hypotheses `hf0`, `hF'`
and `billL` are replaced by the single additive per-window hypothesis (tape law, `liftScore u.x P`, rate `u.rate`)
`hA : diagonal u.trial.tape.toLaw (lit (cutoff P) (liftScore u.x P))/(4*((cutoff P)/2^127)) <= u.rate*(F u.row*L)/(10^6*2^127)`,
the same quantification as in `joinedOffsetAdd`. All other hypotheses (`hv`, `R0`, `low`, `total`, `hd`, `hdPos`, `hdb`, `mean`,
`regular`, `high`, `hF`) and the conclusion `p <= allowanceAt q` are unchanged. The proof is that of `Window.boundOff` with the call
`joinedOffset ... hf0 hF' ... regular billL ...` replaced by `joinedOffsetAdd ... hA ... regular ...`; `funded2754Off` and `ceilingIff`
are used as before.

Why `hf0`/`hF'`/`billL` are gone (A26): the multiplicative share `(1-f)*ev(bill)/2^127 <= ev(rest)` is false when the law puts all mass
on loads <= 2b (rest = 0, bill > 0); the additive diagonal bound needs no lower bound on `rest`.

Constants that became functions of `P`: as in `Window.boundOff` (`ratio P`, `cutoff P`, `liftScore x P`, `readHeader P`,
`conditionalDraw P`). Literals unchanged: `380688`, `2^40`, `2^127`, `10^6`, `2/10^16`, `512`, `Alt131.c`, the nine rows;
`cap heavy lin` stay parameters.

Named hypotheses and 5713 status (none is acceptance-interval item 1 or 15):
(a) `total`, `hd`, `mean`, `regular`, `high`, `low`, `R0` as in `Window.boundOff`;
(b) data supplied by the consumer: `D`, `F`, `L`, `hdPos`;
(c) open at K = 5713, no existing lemma proves them: `hv` (numeric nine-row check on `availableOff`), `hdb`, the header forecast `hF`,
and `hA`. `hA` is NOT discharged by `Mixture.covers` (Alias29Conditional.lean:57): `Block` gives only the value of the fee and of the id,
nothing for `cut(b,.)^2/2^254`; a block-level bound on the value of `cut(b,.)^2/(4b)` by the matching share of `F*L/(10^6*2^127)`
would discharge it.

Joint satisfiability: `D w = cutoff P` and `hA` taken as the diagonal bound itself (as for `windowOffsetAdd`) give `0 < D u.row <= cutoff P`;
`hv` is then `Funded.ValidAt P cap heavy lin` at K = 4379 (`cap = 22451`, `heavy = 3200`, `lin = 40000`, old `Funded.valid`) when `F = 0`, `L = 10^6*(ratio P*u.g.sumFee Load.directFee)`;
the rest are the hypotheses of `Window.boundOff`. -/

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

theorem Window.boundOffAdd {B I K : Type} [Fintype B] [Fintype I] [Fintype K] {q : ℕ} {p : ℚ}
    (P : _root_.Alias29.U2754.DigestP.Point) (D F : Row → ℚ) (L cap heavy lin R : ℚ)
    (hv : FundedOff.ValidAtOff P D F L cap heavy lin) (R0 : 0 ≤ R)
    (u : Window P B I K q p) (low : 380688 ≤ q) {a d : ℚ} (total : a+d ≤ cap) (hd : d ≤ heavy)
    (hdPos : 0 < D u.row) (hdb : D u.row ≤ cutoff P)
    (hA : diagonal u.trial.tape.toLaw (lit (cutoff P) (liftScore u.x P))/(4*((cutoff P)/2^127)) ≤
      u.rate*(F u.row*L)/(10^6*2^127))
    (mean : ratio P*u.g.sumFee Load.linearFee ≤ lin/10^6)
    (regular : ratio P*u.g.sumFee Load.directFee + R ≤ a/10^6)
    (high : ratio P*(u.c.pooledCost + 2/10^16) ≤ d/10^6)
    (hF : ∀ y' : Place → I → ℚ, (∀ j, u.trial.tape.ev (y' j) ≤ u.ν.ev fun k =>
        batch (conditionalDraw P (u.m k) (u.carry k)) (readHeader P (u.m k) j)
          (2^40+u.row.cap) (fun _ => 0) default) → u.trial.tape.ev (sumAt y') ≤ R) :
    p ≤ allowanceAt q := by
  rw [allowanceAt,if_pos (by omega : 100 ≤ q)]
  exact (ceilingIff _ _).mpr (CellChoice.PrefixP.funded2754Off P D F L cap heavy lin hv u.trial u.row u.rate
    u.entry low u.edge
    (joinedOffsetAdd P cap heavy lin (D u.row) (F u.row) L R R0 u.trial u.entry low u.edge u.x total hd hdPos hdb hA
      u.nn u.ν u.m u.g u.localLaw u.carry u.ordinary mean regular u.c high u.big u.y u.large u.e hF u.hdr u.point
      u.early p u.pay)
    u.early p u.pay)

#print axioms Window.boundOffAdd
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
