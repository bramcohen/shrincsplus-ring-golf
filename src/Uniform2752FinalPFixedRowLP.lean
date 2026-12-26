import Uniform2752FinalPLedgerP
import Uniform2752FinalPFixedRow
import Alias29ColumnStopped
import Uniform2752FinalPWindow
import Uniform2752FinalPEarlyLP
import Uniform2752FinalPRowTape
import Uniform2752FinalPInterval
import Uniform2754FinalPReplay
import Uniform2754FinalPLocal

/-!
Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752FinalPFixedRow` (on main); changes: the argument `L : External.Ledger actualLaw largeLaw a d` becomes `L : External.LedgerP actualLaw largeLaw a d` (`LedgerP`: the fields of
`External.Ledger` without `reg`; `Uniform2752FinalPLedgerP`), and the declarations are renamed `fixedRow`→`fixedRowLP`, `singleRow`→`singleRowLP`. Statements and proofs are otherwise those of the landed file (they use only
`L.mean`, `L.hc`, `L.hd`, `L.nx`, `L.ny`, `L.localPrice`). Joint satisfiability: as the landed statement; `External.Ledger.toP` gives a `LedgerP` from any `External.Ledger`.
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
theorem fixedRowLP {H : ℕ} (hE : MeanCapEnds H) (hK : InScanH H P) (cap heavy lin R : ℚ)
    (hv : Draw2754P.Funded.ValidAt P cap heavy lin) (R0 : 0 ≤ R)
    {a d : ℚ} (L : External.LedgerP actualLaw largeLaw a d)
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
      earlyLP hE P hK L ν u adv q w h low edge hw hi,Stopped.split_trial ν G adv q (2^40) w⟩
  exact Draw2754P.Window.bound P cap heavy lin R hv R0 box low total hd mean regular high hF
theorem singleRowLP {H : ℕ} (hE : MeanCapEnds H) (hK : InScanH H P) (cap heavy lin R : ℚ)
    (hv : Draw2754P.Funded.ValidAt P cap heavy lin) (R0 : 0 ≤ R)
    {a₀ d : ℚ} (L : External.LedgerP actualLaw largeLaw a₀ d)
    (total : a₀+d ≤ cap) (hd : d ≤ heavy)
    (mean : Draw2754P.ratio P*actualGrid.sumFee Load.linearFee ≤ lin/10^6)
    (regular : Draw2754P.ratio P*actualGrid.sumFee Load.directFee + R ≤ a₀/10^6)
    (high : Draw2754P.ratio P*(actualHeavy.pooledCost + 2/10^16) ≤ d/10^6)
    (v : Spec P) (a : Adv Salt Msg Answer)
    (hF : HeaderForecast P oneKey (fun _ => v) (fun _ => a) q w R)
    {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi) :
    (sample v.game a q (2^40) w).law.ev (Stopped.charge v.game a q (2^40) w) ≤ allowanceAt q := by
  have t := fixedRowLP P oneKey (fun _ => v) (fun _ => a) q w hE hK cap heavy lin R hv R0 L total hd
    mean regular high hF h low edge hw hi
  rw [Stopped.splitBill,law,jointLaw.ev] at t
  change oneKey.ev (fun _ => (sample v.game a q (2^40) w).law.ev (Stopped.charge v.game a q (2^40) w)) ≤ allowanceAt q at t
  rw [RootGame.const] at t
  exact t

#print axioms fixedRowLP
#print axioms singleRowLP
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
