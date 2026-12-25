import Uniform2754FinalPReplay
import Uniform2752FinalPClean
import Uniform2752FinalPMarks
import Uniform2754HeaderPForecast
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Strong2752P
open Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
variable {S : _root_.Short2755.Primary.RootGame.Alias29.External.Final2752P.ScanSheet}
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct
open Reentry
variable (P : _root_.Alias29.U2754.DigestP.Point)
variable {K Msg : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
    (ν : Law K) (u : K → Spec P) (adv : K → Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "G" => (fun k => Spec.game (u k))
local notation "M" => (fun k => Spec.m (u k))
local notation "T" => (fun k => Wide.Scan2754P.Input.t (Spec.toInput (u k)))
local notation "R" => trial ν G adv q (2^40) w

def headers := view P u adv q w (fun k c H j => Draw2754P.readHeader P (M k) j c H)

theorem headers_ev (j : Place) : (R).tape.ev (headers P u adv q w j) ≤ ν.ev fun k =>
    batch (Draw2754P.conditionalDraw P (M k) (T k)) (Draw2754P.readHeader P (M k) j)
      (2^40+w.cap) (fun _ => 0) default := by
  rw [trial_ev]
  apply RootGame.mono
  intro k
  exact (Draw2754P.all_collected P (u k).m (u k).t (Draw2754P.readHeader P (M k) j) (u k).oth
    (adv k) q (2^40) w.cap).le

/-- Parametric twin of the old `early`: the pair `fit`, `ok` is replaced by `RawAux`, and the
live average bound `≤ 1/2/scaled P` comes from `scaledMeanP` at the raw keys. -/
theorem early (hK : Final2752P.InScan S P) (raw : Final2752P.RawAux S)
    {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi) :
    (R).tape.ev (terminalCost (R).count.n w (R).earlyScore) ≤ q*PrefixMean.fee w :=
  Long.early_bound P q w ν u adv hK hw low edge hi
    (Final2752P.scaledMeanP ν (fun k => (u k).key) adv q w actualLaw largeLaw P hK h low edge hw hi
      raw.mean raw.hc lowPos abovePos (fun k n b => (rangeCover k n b).le)
      _root_.Short2755.Primary.RootGame.Alias29.External.headerOK)
#print axioms headers_ev
#print axioms early
end
end Short2755.Primary.RootGame.Alias29.External.Strong2752P