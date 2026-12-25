import Uniform2752LedgerCore
import Uniform2752FinalPWindow3
import Uniform2752FinalPRow
import Uniform2752FinalPPoint
import Uniform2754FinalPReplay
import Uniform2752FinalPClean
import Uniform2754FinalFixedRow
set_option autoImplicit false
/-! Parametric twin of `Uniform2754FinalFixedRow`: `fixedRow` and `singleRow` at a scan point
`P` in the interval. The pair `fit`, `ok` is replaced by the interval hypothesis `hK` and the
window budget `b`; the raw ledger facts are derived from the budget by `rawAux_of_budget`. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2752P
open Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Windows RateAudit Finset Counter92
open Short2755.Primary.RootGame.Alias29.Draw2752P (WindowSheet)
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
open Distinct Reentry Reentry.Ledger2752 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
variable (P : _root_.Alias29.U2754.DigestP.Point)
variable {K Msg : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
    (ν : Law K) (u : K → Spec P) (adv : K → Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "G" => (fun k => Spec.game (u k))
local notation "M" => (fun k => Spec.m (u k))
local notation "T" => (fun k => Wide.Scan2754P.Input.t (Spec.toInput (u k)))
local notation "I" => Space G adv q (2^40) w
local notation "R" => trial ν G adv q (2^40) w

local notation "X" => ordinary P u adv q w actualLaw
local notation "Y" => high P u adv q w largeLaw
local notation "E" => headers P u adv q w

/-- The two raw ledger facts follow from the window budget (declared in `Strong2754P`). -/
theorem rawAux_of_budget (hK : Final2752P.InScan S P) {L Mm B : ℚ}
    (b : Final2752P.WindowBudget2 S P L Mm B) : Final2752P.RawAux S := by
  have hk : Alt131.K_MSG ≤ P.K := le_trans S.ratio_lo hK.lo
  have hk' : (Alt131.K_MSG : ℚ) ≤ P.K := by exact_mod_cast hk
  have hs : 0 < Draw2754P.ratio P := Draw2754P.ratio_pos P
  have h1 : 1 ≤ Draw2754P.ratio P := by
    unfold Draw2754P.ratio
    rw [le_div_iff₀ (by norm_num)]
    linarith [Draw2754P.kmsg]
  have hc := Draw2752P.c_pos
  have hpi : 0 ≤ Final2752P.PiM Mm := by
    unfold Final2752P.PiM
    exact div_nonneg (by positivity)
      (mul_pos (mul_pos (by norm_num : (0:ℚ) < 2) (mul_pos hc (by norm_num))) (by norm_num)).le
  have hB : B ≤ S.heavyCap := by linarith [b.hd]
  constructor
  · have e1 : Draw2754P.ratio P * Reentry.actualGrid.sumFee Load.linearFee ≤
        Draw2754P.ratio P * (S.linCap/10^6) := by
      refine b.mean.trans ?_
      have := b.rawMean
      linarith
    exact le_of_mul_le_mul_left e1 hs
  · have e1 : Draw2754P.ratio P * (Reentry.actualHeavy.pooledCost + 2/10^16) ≤
        Draw2754P.ratio P * (S.heavyCap/10^6) := by
      refine b.heavy.trans ?_
      have : (S.heavyCap:ℚ)/10^6 ≤ Draw2754P.ratio P * (S.heavyCap/10^6) := by
        have hh : 0 ≤ S.heavyCap := le_trans (add_nonneg b.B_nn hpi) b.hd
        nlinarith
      linarith
    exact le_of_mul_le_mul_left e1 hs

theorem fixedRow (hK : Final2752P.InScan S P) {L Mm B : ℚ}
    (b : Final2752P.WindowBudget2 S P L Mm B) (W : WindowSheet) (link : Final2752P.WindowLink S P W)
    {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi) :
    Stopped.splitBill ν G adv q (2^40) w ≤ W.allowance q := by
  let box : Final2752P.Window P I K q (Stopped.splitBill ν G adv q (2^40) w) :=
    ⟨R,w,r,h,edge,X,
      fun j i => positive (u i.1) actualLaw.score lowPos j (path P u adv q w i),
      ν,M,T,ordinary_replay P ν u adv q w actualLaw,
      Y,high_replay P ν u adv q w largeLaw,
      E,headers_ev P ν u adv q w,point P ν u adv q w,
      early P ν u adv q w hK (rawAux_of_budget P hK b) h low edge hw hi,
      Stopped.split_trial ν G adv q (2^40) w⟩
  exact Final2752P.Window.boundP P hK b W link box low

theorem singleRow (hK : Final2752P.InScan S P) {L Mm B : ℚ}
    (b : Final2752P.WindowBudget2 S P L Mm B) (W : WindowSheet) (link : Final2752P.WindowLink S P W)
    {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi)
    (v : Spec P) (a : Adv Salt Msg Answer) :
    (sample v.game a q (2^40) w).law.ev (Stopped.charge v.game a q (2^40) w) ≤ W.allowance q := by
  have t := fixedRow P oneKey (fun _ => v) (fun _ => a) q w hK b W link h low edge hw hi
  rw [Stopped.splitBill,law,jointLaw.ev] at t
  change oneKey.ev (fun _ => (sample v.game a q (2^40) w).law.ev (Stopped.charge v.game a q (2^40) w)) ≤ W.allowance q at t
  rw [RootGame.const] at t
  exact t
#print axioms rawAux_of_budget
#print axioms fixedRow
#print axioms singleRow
end
end Short2755.Primary.RootGame.Alias29.External.Strong2752P