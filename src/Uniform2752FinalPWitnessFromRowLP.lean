import Uniform2752FinalPLedgerP
import Uniform2752FinalPWitnessFromRow
import Uniform2752FinalPFixedRow
import Uniform2752FinalPWitnessPinned
import Uniform2752FinalPEarlyLP

/-!
Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752FinalPWitnessFromRow` (on main); changes: the argument `L : External.Ledger actualLaw largeLaw a d` becomes `L : External.LedgerP actualLaw largeLaw a d` (`LedgerP`: the fields of
`External.Ledger` without `reg`; `Uniform2752FinalPLedgerP`), and the declarations are renamed `rowWindow`→`rowWindowLP`, `rowWindow_pinned`→`rowWindow_pinnedLP`. Statements and proofs are otherwise those of the landed file (they use only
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
section row
variable (P : _root_.Alias29.U2754.DigestP.Point)
variable {K Msg : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
    (ν : Law K) (u : K → Spec P) (adv : K → Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "G" => (fun k => Spec.game (u k))
local notation "M" => (fun k => Spec.m (u k))
local notation "T" => (fun k => Wide.Scan2754P.Input.t (Spec.toInput (u k)))
local notation "Ix" => Space G adv q (2^40) w
local notation "Tr" => trial ν G adv q (2^40) w
def rowWindowLP {H : ℕ} (hE : MeanCapEnds H) (hK : InScanH H P) {a d : ℚ}
    (L : External.LedgerP actualLaw largeLaw a d) {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi) :
    Draw2754P.Window P Whole Ix K q (Stopped.splitBill ν G adv q (2^40) w) :=
  ⟨Tr,w,r,h,edge,ordinary P u adv q w actualLaw,
      fun j i => positive (u i.1) actualLaw.score lowPos j (path P u adv q w i),
      ν,M,actualGrid,actualLaw,actualHeavy,largeLaw,T,ordinary_replay P ν u adv q w actualLaw,
      _root_.Short2755.Primary.RootGame.Alias29.External.Strong2754P.high P u adv q w largeLaw,high_replay P ν u adv q w largeLaw,
      headers P u adv q w,headers_ev P ν u adv q w,point P ν u adv q w,
      earlyLP hE P hK L ν u adv q w h low edge hw hi,Stopped.split_trial ν G adv q (2^40) w⟩
theorem rowWindow_pinnedLP {H : ℕ} (hE : MeanCapEnds H) (hK : InScanH H P) {a d : ℚ}
    (L : External.LedgerP actualLaw largeLaw a d) {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi) :
    Pinned (rowWindowLP P ν u adv q w hE hK L h low edge hw hi) :=
  ⟨rfl, rfl⟩
end row
variable {K : Type} (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)

#print axioms rowWindowLP
#print axioms rowWindow_pinnedLP
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
