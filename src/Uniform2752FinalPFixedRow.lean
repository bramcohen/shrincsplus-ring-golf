import Alias29ColumnStopped
import Uniform2752FinalPWindow
import Uniform2752FinalPEarly
import Uniform2752FinalPRowTape
import Uniform2752FinalPInterval
import Uniform2754FinalPReplay
import Uniform2754FinalPLocal
/-!
Statement and proofs; built by the lead before landing.

Restates, at any scan point `P : Alias29.U2754.DigestP.Point` (scan count `P.K = 29*P.h`), the two assemblies of
`Uniform2754FinalFixedRow.lean`:
* `Strong2754P.fixedRow` (old `:33-42`): for a law `ν` of specs `u : K → Spec P`, adversaries `adv`, a query count `q` and a row `w`
  of the nine-row table, the split bill of the trial is at most `allowanceAt q`;
* `Strong2754P.singleRow` (old `:44-54`): the same for one spec `v : Spec P` and one adversary `a`, via `oneKey`.
The proofs are the old ones: build the box `Draw2754P.Window` (`Uniform2752FinalPWindow`) from `ordinary_replay`, `high_replay`,
`headers_ev`, `point`, `early`, `positive`, `path`, `Stopped.split_trial` and conclude with `Draw2754P.Window.bound`.
The extra fields of the P window are filled with `g := actualGrid`, `localLaw := actualLaw`, `c := actualHeavy`, `big := largeLaw`,
the carry with `Wide.Scan2754P.Input.t (Spec.toInput (u k))`.

Constants that became functions of `P`: `Spec` (`Spec P`), `Draw2754.Window` (`Draw2754P.Window P`), `Draw2754.ratio`
(`Draw2754P.ratio P`), `Wide.Scan2754.Input` (`Wide.Scan2754P.Input`), `ordinary_replay`, `high_replay`, `headers_ev`, `point`,
`path`, `early` (the P twins of `Uniform2754FinalPReplay`, `Uniform2752FinalPRowTape`, `Uniform2752FinalPEarly`).
Literals that are not functions of `K` and stay as in the old file: `380688`, `2^40`, `2^127`, `512`, `Alt131.c`, the nine rows
`AllRows.rows`, `tightG`, `tightTable`, `allowanceAt`.

Replaced hypotheses: the old `fit : Fits room` and `ok : 0 <= room + Draw2754.gain` are replaced by named hypotheses, listed as
hypotheses (no structure is introduced; the only new definition is `HeaderForecast`, the `hF` of `Window.bound`, which keeps the
statements short because `singleRow` instantiates it at `oneKey`):
* `hE : MeanCapEnds H` and `hK : InScanH H P`, with the upper end `H` of the scan interval a parameter: the acceptance interval
  (CandidateObligations items 1 and 15), consumed by `early`;
* `L : External.Ledger actualLaw largeLaw a d`: the ledger data that `early` takes;
* `hv : Draw2754P.Funded.ValidAt P cap heavy lin`, `R0 : 0 <= R`, `total : a + d <= cap`, `hd : d <= heavy`, `mean`, `regular`, `high`,
  `hF : HeaderForecast P ν u adv q w R`: the named hypotheses of `Draw2754P.Window.bound` (`Uniform2752FinalPWindow`).
`mean`, `regular`, `high` are the three ledger inequalities for `actualGrid` and `actualHeavy` at the P cost scale `ratio P`
(outputs of the old `reprice`, `Uniform2754HeaderLedger.lean:16`).
None of them is a P-scaled budget. Whether the candidate's ledger meets the ledger inequalities, and whether `ValidAt` holds at
`K = 5713`, are separate open numeric items. The 2,754 instances are the old `Ledger2754.unscaled` (`L`), `reprice`
(`total`, `hd`, `mean`, `regular`, `high`) and the old `Funded.valid` (`hv`) at `cap = 22451`, `heavy = 3200`, `lin = 40000`.
No `_5713` corollary is stated: `hv`, `mean`, `regular`, `high`, `hF` and `L` are not discharged by an existing `_5713` lemma.

Joint satisfiability: `MeanCapEnds 5713` is proved (`meanCapEnds_5713`) and `InScanH 5713 P` holds for `4379 <= P.K <= 5713`; at
`K = 4379` the remaining hypotheses are the outputs of `Ledger2754.unscaled`, `reprice`, `Funded.valid` and the old header forecast.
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
variable (P : _root_.Alias29.U2754.DigestP.Point)
variable {K Msg : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
    (ν : Law K) (u : K → Spec P) (adv : K → Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "G" => (fun k => Spec.game (u k))
local notation "M" => (fun k => Spec.m (u k))
local notation "T" => (fun k => Wide.Scan2754P.Input.t (Spec.toInput (u k)))
local notation "Ix" => Space G adv q (2^40) w
local notation "Tr" => trial ν G adv q (2^40) w

/-- The `hF` of `Draw2754P.Window.bound` for the trial of `ν`, `u`, `adv`, `q`, `w`. -/
def HeaderForecast (R : ℚ) : Prop :=
  ∀ y' : Place → Ix → ℚ, (∀ j, (Tr).tape.ev (y' j) ≤ ν.ev fun k =>
      batch (Draw2754P.conditionalDraw P (M k) (T k)) (Draw2754P.readHeader P (M k) j)
        (2^40+w.cap) (fun _ => 0) default) → (Tr).tape.ev (sumAt y') ≤ R


theorem fixedRow {H : ℕ} (hE : MeanCapEnds H) (hK : InScanH H P) (cap heavy lin R : ℚ)
    (hv : Draw2754P.Funded.ValidAt P cap heavy lin) (R0 : 0 ≤ R)
    {a d : ℚ} (L : External.Ledger actualLaw largeLaw a d)
    (total : a+d ≤ cap) (hd : d ≤ heavy)
    (mean : Draw2754P.ratio P*actualGrid.sumFee Load.linearFee ≤ lin/10^6)
    (regular : Draw2754P.ratio P*actualGrid.sumFee Load.directFee + R ≤ a/10^6)
    (high : Draw2754P.ratio P*(actualHeavy.pooledCost + 2/10^16) ≤ d/10^6)
    (hF : HeaderForecast P ν u adv q w R)
    {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi) :
    Stopped.splitBill ν G adv q (2^40) w ≤ allowanceAt q := by
  let box : Draw2754P.Window P Whole Ix K q (Stopped.splitBill ν G adv q (2^40) w) :=
    ⟨Tr,w,r,h,edge,ordinary P u adv q w actualLaw,
      fun j i => positive (u i.1) actualLaw.score lowPos j (path P u adv q w i),
      ν,M,actualGrid,actualLaw,actualHeavy,largeLaw,T,ordinary_replay P ν u adv q w actualLaw,
      _root_.Short2755.Primary.RootGame.Alias29.External.Strong2754P.high P u adv q w largeLaw,high_replay P ν u adv q w largeLaw,
      headers P u adv q w,headers_ev P ν u adv q w,point P ν u adv q w,
      early hE P hK L ν u adv q w h low edge hw hi,Stopped.split_trial ν G adv q (2^40) w⟩
  exact Draw2754P.Window.bound P cap heavy lin R hv R0 box low total hd mean regular high hF

theorem singleRow {H : ℕ} (hE : MeanCapEnds H) (hK : InScanH H P) (cap heavy lin R : ℚ)
    (hv : Draw2754P.Funded.ValidAt P cap heavy lin) (R0 : 0 ≤ R)
    {a₀ d : ℚ} (L : External.Ledger actualLaw largeLaw a₀ d)
    (total : a₀+d ≤ cap) (hd : d ≤ heavy)
    (mean : Draw2754P.ratio P*actualGrid.sumFee Load.linearFee ≤ lin/10^6)
    (regular : Draw2754P.ratio P*actualGrid.sumFee Load.directFee + R ≤ a₀/10^6)
    (high : Draw2754P.ratio P*(actualHeavy.pooledCost + 2/10^16) ≤ d/10^6)
    (v : Spec P) (a : Adv Salt Msg Answer)
    (hF : HeaderForecast P oneKey (fun _ => v) (fun _ => a) q w R)
    {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi) :
    (sample v.game a q (2^40) w).law.ev (Stopped.charge v.game a q (2^40) w) ≤ allowanceAt q := by
  have t := fixedRow P oneKey (fun _ => v) (fun _ => a) q w hE hK cap heavy lin R hv R0 L total hd
    mean regular high hF h low edge hw hi
  rw [Stopped.splitBill,law,jointLaw.ev] at t
  change oneKey.ev (fun _ => (sample v.game a q (2^40) w).law.ev (Stopped.charge v.game a q (2^40) w)) ≤ allowanceAt q at t
  rw [RootGame.const] at t
  exact t
#print axioms fixedRow
#print axioms singleRow
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
