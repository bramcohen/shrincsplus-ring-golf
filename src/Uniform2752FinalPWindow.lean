import Uniform2752FinalPJoined
import Uniform2752FinalPFunded
import Uniform2754DrawPReplay
import Alias29ExternalTotal

/-! Statement and proofs; built by the lead before landing.

Scan-point twin, in namespace `Draw2754P`, for a scan point `P : DigestP.Point` (`P.K = 29*P.h`), of the structure `Window` and of
`Window.bound` (Uniform2754FinalWindow.lean:15-43).

Constants that became functions of `P`: `carry : K → Carry` -> `carry : K → DigestP.Carry P`, `replay` -> `replay P`,
`liftScore x` -> `liftScore x P`, `conditionalDraw` -> `conditionalDraw P`, `readHeader` -> `readHeader P`.
The fixed `actualLaw`, `actualGrid`, `largeLaw`, `actualHeavy` of the old file are fields `localLaw`, `g`, `big` (with `c`) of the structure,
and `large` is the unfolded form with `big.readAt` used by `joined` of Uniform2752FinalPJoined (copied exactly).
Literals that are not functions of `K` and stay as in the old file: `380688`, `2^40`, `2^127`, `512`, `Alt131.c`, the nine rows.

Hypotheses of `Window.bound`: they replace `Ledger2754.Fits room` and `ok : 0 ≤ room + Draw2754.gain`; they are the hypotheses of
`joined` (Uniform2752FinalPJoined), named as there:
* `hv : Funded.ValidAt P cap heavy lin`, the nine-row numeric check;
* `total : a + d ≤ cap`, `hd : d ≤ heavy`, `mean`, `regular`, `high`: the ledger inequalities (the four outputs of `reprice`);
* `hF`: the header forecast at `readHeader P` with reserve `R`, `R0 : 0 ≤ R`.
None of them is an acceptance-interval item (1, 15). No P-scaled budget and no 22400 claim at K = 5713 is made here. Whether the
candidate's ledger meets these inequalities is the numeric bill of the candidate tables, a separate open item; the 2,754 instance
is `reprice` (Uniform2754HeaderLedger.lean:16).

Joint satisfiability: at K = 4379 with `cap = 22451`, `heavy = 3200`, `lin = 40000`, `R = 157263/10^12` they are the outputs of `reprice`
together with the old `header_forecast`. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch Reentry
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open CellChoice.Build
open scoped ENNReal

structure Window (P : _root_.Alias29.U2754.DigestP.Point) (B I K : Type) [Fintype B] [Fintype I] [Fintype K]
    (q : ℕ) (p : ℚ) where
  trial : Trial I q
  row : Row
  rate : ℚ
  entry : (row,rate) ∈ AllRows.rows
  edge : row.lo ≤ q ∨ row = tightG
  x : Place → I → ℚ
  nn : ∀ j i, 0 ≤ x j i
  ν : Law K
  m : K → Mask (Fin 512)
  g : Load.Grid B
  localLaw : Load.TableLaw g
  c : Load.Charges
  big : Load.HighLaw c
  carry : K → _root_.Alias29.U2754.DigestP.Carry P
  ordinary : replay P localLaw row ν m trial.tape.toLaw x carry
  y : Place → I → ℚ
  large : ∀ j, trial.tape.toLaw.ev (y j) ≤ ν.ev fun k =>
    batch (conditionalDraw P (m k) (carry k)) (big.readAt m k j)
      (2^40+row.cap) (fun _ => 0) default
  e : Place → I → ℚ
  hdr : ∀ j, trial.tape.ev (e j) ≤ ν.ev fun k =>
    batch (conditionalDraw P (m k) (carry k)) (readHeader P (m k) j)
      (2^40+row.cap) (fun _ => 0) default
  point : ∀ i, trial.tape.mx i ≤ max Alt131.c (sumAt (liftScore x P) i / 2^127) +
    (sumAt (liftScore y P) i + sumAt e i)/2^127
  early : trial.tape.ev (terminalCost trial.count.n row trial.earlyScore) ≤ q*PrefixMean.fee row
  pay : p ≤ trial.tape.cost q + trial.tape.ev (terminalCost trial.count.n row trial.earlyScore)

theorem Window.bound {B I K : Type} [Fintype B] [Fintype I] [Fintype K] {q : ℕ} {p : ℚ}
    (P : _root_.Alias29.U2754.DigestP.Point) (cap heavy lin R : ℚ)
    (hv : Funded.ValidAt P cap heavy lin) (R0 : 0 ≤ R)
    (u : Window P B I K q p) (low : 380688 ≤ q) {a d : ℚ} (total : a+d ≤ cap) (hd : d ≤ heavy)
    (mean : ratio P*u.g.sumFee Load.linearFee ≤ lin/10^6)
    (regular : ratio P*u.g.sumFee Load.directFee + R ≤ a/10^6)
    (high : ratio P*(u.c.pooledCost + 2/10^16) ≤ d/10^6)
    (hF : ∀ y' : Place → I → ℚ, (∀ j, u.trial.tape.ev (y' j) ≤ u.ν.ev fun k =>
        batch (conditionalDraw P (u.m k) (u.carry k)) (readHeader P (u.m k) j)
          (2^40+u.row.cap) (fun _ => 0) default) → u.trial.tape.ev (sumAt y') ≤ R) :
    p ≤ allowanceAt q := by
  rw [allowanceAt,if_pos (by omega : 100 ≤ q)]
  exact (ceilingIff _ _).mpr (joined P cap heavy lin R hv R0 u.trial u.entry low u.edge u.x total hd u.nn u.ν
    u.m u.g u.localLaw u.carry u.ordinary mean regular u.c high u.big u.y u.large u.e hF u.hdr u.point u.early p u.pay)

#print axioms Window.bound
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
