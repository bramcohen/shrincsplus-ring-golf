import Uniform2752FinalPAveraged
import Uniform2752FinalPTopPoint36Cells
import Uniform2752FinalPTopPoint36Comparison
import Uniform2752FinalPTopPoint36ComparisonTrue
import Uniform2752FinalPTopPoint36Records
import Uniform2752FinalPTopPoint36RecordsB
import Uniform2752FinalPTopPoint36RecordsGap
import Uniform2752FinalPLawFixed
/-!
# The 2,752 tops at the fixed-failure key law

Each top below takes `law : Laws keys fail` with `keys` and `fail` free. `law_fixed z opponent`
(Uniform2752FinalPLawFixed) proves `Laws (original (runDomain z opponent)) (fixedFailures z opponent)`
with no hypothesis. Each `*_fixed` is its top at `K = Seed (runDomain z opponent)`,
`keys = original (runDomain z opponent)` and `fail = fixedFailures z opponent`, with `law`
discharged by `law_fixed`. Every other hypothesis is kept verbatim.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
noncomputable section

section
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754
open Final2754P.Interval
variable (z : _root_.Alias29.U2754.Images.Kept.Service)
    (opponent : ShrincsGolf.Adversary _root_.Alias29.U2754.Images.Kept.size)
include z opponent
variable {Msg C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (P : _root_.Alias29.U2754.DigestP.Point)
    (coin : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → Law C)
    (v : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → C → Wide.Scan2754P.Input P) (adv : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → C → Adv Salt Msg Answer) (n : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → C → ℕ)
    (Q : ℕ) (amount gap : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → ℝ≥0∞) (actual : ℝ≥0∞)

theorem underAverage_fixed {H : ℕ} (hE : MeanCapEnds H) (hS : EndSmaller H) (hK : InScanH H P)
    (cap heavy lin R : ℚ) (hv : Draw2754P.Funded.ValidAt P cap heavy lin) (R0 : 0 ≤ R)
    {aL dL : ℚ} (L : External.Ledger actualLaw largeLaw aL dL)
    (total : aL+dL ≤ cap) (hd : dL ≤ heavy)
    (mean : Draw2754P.ratio P*actualGrid.sumFee Load.linearFee ≤ lin/10^6)
    (regular : Draw2754P.ratio P*actualGrid.sumFee Load.directFee + R ≤ aL/10^6)
    (high : Draw2754P.ratio P*(actualHeavy.pooledCost + 2/10^16) ≤ dL/10^6)
    {d B : ℚ} (F : Final2754P.ShortWeak P d B)
    (hF : ∀ {M : Type} [Fintype M] [DecidableEq M] (v : Spec P) (a : Adv Salt M Answer) (z : Row),
      z ∈ tightTable → HeaderForecast P oneKey (fun _ => v) (fun _ => a) (Q-2) z R)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127) (hn : ∀ k i, n k i ≤ 2^41)
    (c : Comparison P (Strong2754.JointServices.KeptNet.fixedFailures z opponent) coin v adv n Q amount gap)
    (loss : expectedValue (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent)) gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact underAverage (keys := (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent))) (fail := (Strong2754.JointServices.KeptNet.fixedFailures z opponent))
    (law := Strong2754.JointServices.KeptNet.law_fixed z opponent) (P := P) (coin := coin) (v := v) (adv := adv) (n := n) (Q := Q) (amount := amount) (gap := gap) (actual := actual) (H := H) (hE := hE) (hS := hS) (hK := hK) (cap := cap) (heavy := heavy) (lin := lin) (R := R) (hv := hv) (R0 := R0) (aL := aL) (dL := dL) (L := L) (total := total) (hd := hd) (mean := mean) (regular := regular) (high := high) (d := d) (B := B) (F := F) (hF := hF) (low := low) (hi := hi) (hn := hn) (c := c) (loss := loss) (top := top)

#print axioms underAverage_fixed
end

section
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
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
open Draw2754P.FundedOffPoint
variable (z : _root_.Alias29.U2754.Images.Kept.Service)
    (opponent : ShrincsGolf.Adversary _root_.Alias29.U2754.Images.Kept.size)
include z opponent
variable  (pay : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)

theorem witnessed_point2752_36cCells_fixed {qMean qFee : Reentry.Rates} {a dd : ℚ}
    (cellMean : ∀ k i, Reentry.tableRead Load.linearFee k i ≤ qMean k i)
    (cellFee : ∀ k i, Reentry.tableRead Load.directFee k i ≤ qFee k i)
    (total : a+dd ≤ 21150) (hd : dd ≤ 1150)
    (hm : Draw2754P.ratio point2752 * tableCost qMean ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * tableCost qFee +
      (30980811/151000000000000 : ℚ) ≤ a/10^6)
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 92/10^6 + 2/10^16) ≤ dd/10^6)
    (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : 380688 ≤ Q-2 →
      ∀ k i, (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) ≤ quoteDiag k i)
    (c : ℚ) (hcol : Draw2754P.ratio point2752 * Reentry.tableCost quoteDiag ≤ c)
    (hc : c ≤ (36/100 * 19573)/10^6)
    (low : 3 ≤ Q)
    (short : ∀ k, strong ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k) → Q-2 < 380688 →
      ∃ u, pay k ≤ ENNReal.ofReal (shortBill 6 (Q-2) u:ℝ))
    (data : ∀ k, strong ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k) → 380688 ≤ Q-2 →
      ∃ (J : Type) (_ : Fintype J) (Msg : Type) (_ : Fintype Msg) (_ : DecidableEq Msg)
        (ν : Law J) (u : J → Spec point2752) (adv : J → Adv Salt Msg Answer) (w : Row) (r : ℚ),
        (w,r) ∈ AllRows.rows ∧ (w.lo ≤ Q-2 ∨ w = tightG) ∧ w ∈ tightTable ∧ Q-2 ≤ w.hi ∧
        pay k ≤ Stopped.splitRisk ν (fun j => Spec.game (u j)) adv (Q-2))
    (weak : ∀ k, ¬strong ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k) → ∀ h : usable ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k),
      ∃ w t n, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
        2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41 ∧
        pay k ≤ ENNReal.ofReal (Wide.Scan2754P.weakBill point2752 h (Q-2) w t n:ℝ))
    (unit : ∀ k, ¬usable ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k) → pay k ≤ 1)
    (bridge : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      (expectedValue (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent)) pay + ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact witnessed_point2752_36cCells (keys := (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent))) (fail := (Strong2754.JointServices.KeptNet.fixedFailures z opponent))
    (law := Strong2754.JointServices.KeptNet.law_fixed z opponent) (pay := pay) (Q := Q) (actual := actual) (qMean := qMean) (qFee := qFee) (a := a) (dd := dd) (cellMean := cellMean) (cellFee := cellFee) (total := total) (hd := hd) (hm := hm) (hr := hr) (hh := hh) (quoteDiag := quoteDiag) (cellDiag := cellDiag) (c := c) (hcol := hcol) (hc := hc) (low := low) (short := short) (data := data) (weak := weak) (unit := unit) (bridge := bridge)

#print axioms witnessed_point2752_36cCells_fixed
end

section
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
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
open Draw2754P.FundedOffPoint
variable (z : _root_.Alias29.U2754.Images.Kept.Service)
    (opponent : ShrincsGolf.Adversary _root_.Alias29.U2754.Images.Kept.size)
include z opponent
variable {Msg C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (coin : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → Law C)
    (v : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → C → Wide.Scan2754P.Input point2752) (adv : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → C → Adv Salt Msg Answer) (n : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → C → ℕ)
    (Q : ℕ) (amount gap : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → ℝ≥0∞) (actual : ℝ≥0∞)

theorem witnessed_point2752_36cComparison_fixed {qMean qFee : Reentry.Rates} {a dd : ℚ}
    (cellMean : ∀ k i, Reentry.tableRead Load.linearFee k i ≤ qMean k i)
    (cellFee : ∀ k i, Reentry.tableRead Load.directFee k i ≤ qFee k i)
    (total : a+dd ≤ 21150) (hd : dd ≤ 1150)
    (hm : Draw2754P.ratio point2752 * tableCost qMean ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * tableCost qFee +
      (30980811/151000000000000 : ℚ) ≤ a/10^6)
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 92/10^6 + 2/10^16) ≤ dd/10^6)
    (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : 380688 ≤ Q-2 →
      ∀ k i, (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) ≤ quoteDiag k i)
    (c : ℚ) (hcol : Draw2754P.ratio point2752 * Reentry.tableCost quoteDiag ≤ c)
    (hc : c ≤ (36/100 * 19573)/10^6)
    (low : 3 ≤ Q)
    (cmp : Comparison point2752 (Strong2754.JointServices.KeptNet.fixedFailures z opponent) coin v adv n Q amount gap) (hi : Q-2 ≤ 2^127)
    (short : ∀ k, strong ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k) → Q-2 < 380688 →
      ∃ u, amount k - gap k ≤ ENNReal.ofReal (shortBill 6 (Q-2) u:ℝ))
    (weak : ∀ k, ¬strong ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k) → ∀ h : usable ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k),
      ∃ w t n, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
        2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41 ∧
        amount k - gap k ≤ ENNReal.ofReal (Wide.Scan2754P.weakBill point2752 h (Q-2) w t n:ℝ))
    (loss : expectedValue (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent)) gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact witnessed_point2752_36cComparison (keys := (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent))) (fail := (Strong2754.JointServices.KeptNet.fixedFailures z opponent))
    (law := Strong2754.JointServices.KeptNet.law_fixed z opponent) (coin := coin) (v := v) (adv := adv) (n := n) (Q := Q) (amount := amount) (gap := gap) (actual := actual) (qMean := qMean) (qFee := qFee) (a := a) (dd := dd) (cellMean := cellMean) (cellFee := cellFee) (total := total) (hd := hd) (hm := hm) (hr := hr) (hh := hh) (quoteDiag := quoteDiag) (cellDiag := cellDiag) (c := c) (hcol := hcol) (hc := hc) (low := low) (cmp := cmp) (hi := hi) (short := short) (weak := weak) (loss := loss) (top := top)

#print axioms witnessed_point2752_36cComparison_fixed
end

section
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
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
open Draw2754P.FundedOffPoint
variable (z : _root_.Alias29.U2754.Images.Kept.Service)
    (opponent : ShrincsGolf.Adversary _root_.Alias29.U2754.Images.Kept.size)
include z opponent
variable {Msg C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (coin : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → Law C)
    (v : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → C → Wide.Scan2754P.Input point2752) (adv : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → C → Adv Salt Msg Answer) (n : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → C → ℕ)
    (Q : ℕ) (amount gap : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → ℝ≥0∞) (actual : ℝ≥0∞)

theorem witnessed_point2752_36cComparisonTrue_fixed {qMean qFee qFeeL : Reentry.Rates} {a aL dd : ℚ}
    (cellMean : ∀ k i, Reentry.tableRead Load.linearFee k i ≤ qMean k i)
    (cellFee : ∀ k i, Reentry.tableRead Draw2754P.trueDirectFee k i ≤ qFee k i)
    (cellFeeL : ∀ k i, Reentry.tableRead Load.directFee k i ≤ qFeeL k i)
    (total : a+dd ≤ 21150) (totalL : aL+dd ≤ 21423) (hd : dd ≤ 1150)
    (hm : Draw2754P.ratio point2752 * tableCost qMean ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * tableCost qFee +
      (30980811/151000000000000 : ℚ) ≤ a/10^6)
    (hrL : Draw2754P.ratio point2752 * tableCost qFeeL +
      (30980811/151000000000000 : ℚ) ≤ aL/10^6)
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 92/10^6 + 2/10^16) ≤ dd/10^6)
    (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : 380688 ≤ Q-2 →
      ∀ k i, (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) ≤ quoteDiag k i)
    (c : ℚ) (hcol : Draw2754P.ratio point2752 * Reentry.tableCost quoteDiag ≤ c)
    (hc : c ≤ (36/100 * 19573)/10^6)
    (low : 3 ≤ Q)
    (cmp : Comparison point2752 (Strong2754.JointServices.KeptNet.fixedFailures z opponent) coin v adv n Q amount gap) (hi : Q-2 ≤ 2^127)
    (short : ∀ k, strong ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k) → Q-2 < 380688 →
      ∃ u, amount k - gap k ≤ ENNReal.ofReal (shortBill 6 (Q-2) u:ℝ))
    (weak : ∀ k, ¬strong ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k) → ∀ h : usable ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k),
      ∃ w t n, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
        2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41 ∧
        amount k - gap k ≤ ENNReal.ofReal (Wide.Scan2754P.weakBill point2752 h (Q-2) w t n:ℝ))
    (loss : expectedValue (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent)) gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact witnessed_point2752_36cComparisonTrue (keys := (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent))) (fail := (Strong2754.JointServices.KeptNet.fixedFailures z opponent))
    (law := Strong2754.JointServices.KeptNet.law_fixed z opponent) (coin := coin) (v := v) (adv := adv) (n := n) (Q := Q) (amount := amount) (gap := gap) (actual := actual) (qMean := qMean) (qFee := qFee) (qFeeL := qFeeL) (a := a) (aL := aL) (dd := dd) (cellMean := cellMean) (cellFee := cellFee) (cellFeeL := cellFeeL) (total := total) (totalL := totalL) (hd := hd) (hm := hm) (hr := hr) (hrL := hrL) (hh := hh) (quoteDiag := quoteDiag) (cellDiag := cellDiag) (c := c) (hcol := hcol) (hc := hc) (low := low) (cmp := cmp) (hi := hi) (short := short) (weak := weak) (loss := loss) (top := top)

#print axioms witnessed_point2752_36cComparisonTrue_fixed
end

section
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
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
open Draw2754P.FundedOffPoint
variable (z : _root_.Alias29.U2754.Images.Kept.Service)
    (opponent : ShrincsGolf.Adversary _root_.Alias29.U2754.Images.Kept.size)
include z opponent
variable {E : Type} [Fintype E] (ξ : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → Law E) (p : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → E → Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical.BasisP point2752) (Q : ℕ)
    (x : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → E → _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.Dispatch Q)
    (a : ∀ k e r H, (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.plan (x k) e).Retained ((p k e.1).scene ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k)).game r H)
    (amount gap raw : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → ℝ≥0∞) (b : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → ℚ) (actual : ℝ≥0∞)

theorem witnessed_point2752_36cRecords_fixed (A : Set (Fin 3 × Fin 28))
    (D : ∀ k i, (k,i) ∉ A → Reentry.CellData k i)
    {a' dd : ℚ}
    (total : a'+dd ≤ 21150) (hd : dd ≤ 1150)
    (hm : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.ScalarStore.qMeanS A D) ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.ScalarStore.qFeeS A D) +
      (30980811/151000000000000 : ℚ) ≤ a'/10^6)
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 92/10^6 + 2/10^16) ≤ dd/10^6)
    (c : ℚ) (hcol : Draw2754P.ratio point2752 * Reentry.tableCost (Uniform2754.ChainDetailed.ScalarStore.quoteDiagS A D) ≤ c)
    (hc : c ≤ (36/100 * 19573)/10^6)
    (low : 3 ≤ Q)
    (env : ∀ k h, Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.Kept.EnvironmentP (ξ k) point2752 (p k) ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k) (x k) (a k) (amount k) (raw k) (b k) h)
    (debit : ∀ k, usable ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k) → ENNReal.ofReal (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.retryShare Q (b k) : ℝ) + raw k ≤ gap k)
    (other : ∀ k, ¬usable ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k) → amount k ≤ 1)
    (hi : Q-2 ≤ 2^127)
    (short : ∀ k, strong ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k) → Q-2 < 380688 →
      ∃ u, amount k - gap k ≤ ENNReal.ofReal (shortBill 6 (Q-2) u:ℝ))
    (weak : ∀ k, ¬strong ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k) → ∀ h : usable ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k),
      ∃ w t n, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
        2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41 ∧
        amount k - gap k ≤ ENNReal.ofReal (Wide.Scan2754P.weakBill point2752 h (Q-2) w t n:ℝ))
    (loss : expectedValue (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent)) gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact witnessed_point2752_36cRecords (keys := (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent))) (fail := (Strong2754.JointServices.KeptNet.fixedFailures z opponent))
    (law := Strong2754.JointServices.KeptNet.law_fixed z opponent) (ξ := ξ) (p := p) (Q := Q) (x := x) (a := a) (amount := amount) (gap := gap) (raw := raw) (b := b) (actual := actual) (A := A) (D := D) (total := total) (hd := hd) (hm := hm) (hr := hr) (hh := hh) (c := c) (hcol := hcol) (hc := hc) (low := low) (env := env) (debit := debit) (other := other) (hi := hi) (short := short) (weak := weak) (loss := loss) (top := top)

#print axioms witnessed_point2752_36cRecords_fixed
end

section
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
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
open Draw2754P.FundedOffPoint
variable (z : _root_.Alias29.U2754.Images.Kept.Service)
    (opponent : ShrincsGolf.Adversary _root_.Alias29.U2754.Images.Kept.size)
include z opponent
variable {E : Type} [Fintype E] (ξ : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → Law E) (p : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → E → Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical.BasisP point2752) (Q : ℕ)
    (x : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → E → _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.Dispatch Q)
    (a : ∀ k e r H, (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.plan (x k) e).Retained ((p k e.1).scene ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k)).game r H)
    (amount gap raw : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → ℝ≥0∞) (b : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → ℚ) (actual : ℝ≥0∞)

theorem witnessed_point2752_36cRecordsB_fixed (A : Set (Fin 3 × Fin 28))
    (D : ∀ k i, (k,i) ∉ A → Reentry.CellDataB k i)
    {a' dd : ℚ}
    (total : a'+dd ≤ 21150) (hd : dd ≤ 1150)
    (hm : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.qMeanSB A D) ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.qFeeSB A D) +
      (30980811/151000000000000 : ℚ) ≤ a'/10^6)
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 92/10^6 + 2/10^16) ≤ dd/10^6)
    (c : ℚ) (hcol : Draw2754P.ratio point2752 * Reentry.tableCost (Uniform2754.ChainDetailed.quoteDiagSB A D) ≤ c)
    (hc : c ≤ (36/100 * 19573)/10^6)
    (low : 3 ≤ Q)
    (env : ∀ k h, Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.Kept.EnvironmentP (ξ k) point2752 (p k) ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k) (x k) (a k) (amount k) (raw k) (b k) h)
    (debit : ∀ k, usable ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k) → ENNReal.ofReal (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.retryShare Q (b k) : ℝ) + raw k ≤ gap k)
    (other : ∀ k, ¬usable ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k) → amount k ≤ 1)
    (hi : Q-2 ≤ 2^127)
    (short : ∀ k, strong ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k) → Q-2 < 380688 →
      ∃ u, amount k - gap k ≤ ENNReal.ofReal (shortBill 6 (Q-2) u:ℝ))
    (weak : ∀ k, ¬strong ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k) → ∀ h : usable ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k),
      ∃ w t n, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
        2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41 ∧
        amount k - gap k ≤ ENNReal.ofReal (Wide.Scan2754P.weakBill point2752 h (Q-2) w t n:ℝ))
    (loss : expectedValue (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent)) gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact witnessed_point2752_36cRecordsB (keys := (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent))) (fail := (Strong2754.JointServices.KeptNet.fixedFailures z opponent))
    (law := Strong2754.JointServices.KeptNet.law_fixed z opponent) (ξ := ξ) (p := p) (Q := Q) (x := x) (a := a) (amount := amount) (gap := gap) (raw := raw) (b := b) (actual := actual) (A := A) (D := D) (total := total) (hd := hd) (hm := hm) (hr := hr) (hh := hh) (c := c) (hcol := hcol) (hc := hc) (low := low) (env := env) (debit := debit) (other := other) (hi := hi) (short := short) (weak := weak) (loss := loss) (top := top)

#print axioms witnessed_point2752_36cRecordsB_fixed
end

section
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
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
open Draw2754P.FundedOffPoint
variable (z : _root_.Alias29.U2754.Images.Kept.Service)
    (opponent : ShrincsGolf.Adversary _root_.Alias29.U2754.Images.Kept.size)
include z opponent
variable {E : Type} [Fintype E] (ξ : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → Law E) (p : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → E → Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical.BasisP point2752) (Q : ℕ)
    (x : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → E → _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.Dispatch Q)
    (a : ∀ k e r H, (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.plan (x k) e).Retained ((p k e.1).scene ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k)).game r H)
    (amount gap raw : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → ℝ≥0∞) (b : (Experiment.Seed (Strong2754.JointServices.KeptNet.runDomain z opponent)) → ℚ) (actual : ℝ≥0∞)

theorem witnessed_point2752_36cRecordsGap_fixed (A : Set (Fin 3 × Fin 28))
    (D : ∀ k i, (k,i) ∉ A → Reentry.CellDataB k i)
    {a' dd : ℚ}
    (total : a'+dd ≤ 21150) (hd : dd ≤ 1150)
    (hm : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.qMeanSB A D) ≤ 40000/10^6)
    (hr : Draw2754P.ratio point2752 * tableCost (Uniform2754.ChainDetailed.qFeeSB A D) +
      (30980811/151000000000000 : ℚ) ≤ a'/10^6)
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 92/10^6 + 2/10^16) ≤ dd/10^6)
    (c : ℚ) (hcol : Draw2754P.ratio point2752 * Reentry.tableCost (Uniform2754.ChainDetailed.quoteDiagSB A D) ≤ c)
    (hc : c ≤ (36/100 * 19573)/10^6)
    (low : 3 ≤ Q)
    (env : ∀ k h, Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.Kept.EnvironmentP (ξ k) point2752 (p k) ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k) (x k) (a k) (amount k) (raw k) (b k) h)
    (other : ∀ k, ¬usable ((Strong2754.JointServices.KeptNet.fixedFailures z opponent) k) → amount k ≤ 1)
    (hi : Q-2 ≤ 2^127)
    (loss : expectedValue (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent)) (gapOf (Strong2754.JointServices.KeptNet.fixedFailures z opponent) Q b raw) ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact witnessed_point2752_36cRecordsGap (keys := (Experiment.original (Strong2754.JointServices.KeptNet.runDomain z opponent))) (fail := (Strong2754.JointServices.KeptNet.fixedFailures z opponent))
    (law := Strong2754.JointServices.KeptNet.law_fixed z opponent) (ξ := ξ) (p := p) (Q := Q) (x := x) (a := a) (amount := amount) (raw := raw) (b := b) (actual := actual) (A := A) (D := D) (total := total) (hd := hd) (hm := hm) (hr := hr) (hh := hh) (c := c) (hcol := hcol) (hc := hc) (low := low) (env := env) (other := other) (hi := hi) (loss := loss) (top := top)

#print axioms witnessed_point2752_36cRecordsGap_fixed
end

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
