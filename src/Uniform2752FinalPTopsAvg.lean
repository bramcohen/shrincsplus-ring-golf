import Uniform2752FinalPAveraged
import Uniform2752FinalPTopPoint36Cells
import Uniform2752FinalPTopPoint36Comparison
import Uniform2752FinalPTopPoint36ComparisonTrue
import Uniform2752FinalPTopPoint36Records
import Uniform2752FinalPTopPoint36RecordsB
import Uniform2752FinalPTopPoint36RecordsGap
import Uniform2752MaskAverage
/-!
# The 2,752 tops at the §5.1 product key

FailureScope §5.1: the tops are applied at `keys = avgKeys nu (original Dm)` (draw ρ from the
installed table, then sk and the source table) with `fail = productFail Lm Wm`, i.e.
`fail (ρ, sk, x) = mask Lm (Wm ρ) (sk, x)`. `law` is discharged by `law_installed Lm Wm hbm`
(Uniform2752MaskAverage, the total-probability step on each of the seven fields). Every other
hypothesis is kept verbatim; in particular `loss` and `top` are about the joint means over the
product key, as §5.1 requires (no per-ρ bound is assumed).

NAMED INPUTS carried: `Lm` (layout), `Wm ρ` (§2.2 witnesses) and `hbm` (per-ρ `Bounds`, §4).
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
variable {Dm : Finset ShrincsGolf.Query} (Lm : ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.Layout Dm)
    (Wm : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.Witness Dm)
    (hbm : _root_.Uniform2752.Reuse.Mask.NuBounds Lm Wm)
include Lm Wm hbm
variable {Msg C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (P : _root_.Alias29.U2754.DigestP.Point)
    (coin : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → Law C)
    (v : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Wide.Scan2754P.Input P) (adv : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Adv Salt Msg Answer) (n : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → ℕ)
    (Q : ℕ) (amount gap : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℝ≥0∞) (actual : ℝ≥0∞)

theorem underAverage_avg {H : ℕ} (hE : MeanCapEnds H) (hS : EndSmaller H) (hK : InScanH H P)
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
    (c : Comparison P (_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) coin v adv n Q amount gap)
    (loss : expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact underAverage (keys := (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm))) (fail := (_root_.Uniform2752.Reuse.Mask.productFail Lm Wm))
    (law := _root_.Uniform2752.Reuse.Mask.law_installed Lm Wm hbm) (P := P) (coin := coin) (v := v) (adv := adv) (n := n) (Q := Q) (amount := amount) (gap := gap) (actual := actual) (H := H) (hE := hE) (hS := hS) (hK := hK) (cap := cap) (heavy := heavy) (lin := lin) (R := R) (hv := hv) (R0 := R0) (aL := aL) (dL := dL) (L := L) (total := total) (hd := hd) (mean := mean) (regular := regular) (high := high) (d := d) (B := B) (F := F) (hF := hF) (low := low) (hi := hi) (hn := hn) (c := c) (loss := loss) (top := top)

#print axioms underAverage_avg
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
variable {Dm : Finset ShrincsGolf.Query} (Lm : ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.Layout Dm)
    (Wm : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.Witness Dm)
    (hbm : _root_.Uniform2752.Reuse.Mask.NuBounds Lm Wm)
include Lm Wm hbm
variable  (pay : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)

theorem witnessed_point2752_36cCells_avg {qMean qFee : Reentry.Rates} {a dd : ℚ}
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
    (short : ∀ k, strong ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k) → Q-2 < 380688 →
      ∃ u, pay k ≤ ENNReal.ofReal (shortBill 6 (Q-2) u:ℝ))
    (data : ∀ k, strong ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k) → 380688 ≤ Q-2 →
      ∃ (J : Type) (_ : Fintype J) (Msg : Type) (_ : Fintype Msg) (_ : DecidableEq Msg)
        (ν : Law J) (u : J → Spec point2752) (adv : J → Adv Salt Msg Answer) (w : Row) (r : ℚ),
        (w,r) ∈ AllRows.rows ∧ (w.lo ≤ Q-2 ∨ w = tightG) ∧ w ∈ tightTable ∧ Q-2 ≤ w.hi ∧
        pay k ≤ Stopped.splitRisk ν (fun j => Spec.game (u j)) adv (Q-2))
    (weak : ∀ k, ¬strong ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k) → ∀ h : usable ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k),
      ∃ w t n, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
        2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41 ∧
        pay k ≤ ENNReal.ofReal (Wide.Scan2754P.weakBill point2752 h (Q-2) w t n:ℝ))
    (unit : ∀ k, ¬usable ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k) → pay k ≤ 1)
    (bridge : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      (expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) pay + ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact witnessed_point2752_36cCells (keys := (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm))) (fail := (_root_.Uniform2752.Reuse.Mask.productFail Lm Wm))
    (law := _root_.Uniform2752.Reuse.Mask.law_installed Lm Wm hbm) (pay := pay) (Q := Q) (actual := actual) (qMean := qMean) (qFee := qFee) (a := a) (dd := dd) (cellMean := cellMean) (cellFee := cellFee) (total := total) (hd := hd) (hm := hm) (hr := hr) (hh := hh) (quoteDiag := quoteDiag) (cellDiag := cellDiag) (c := c) (hcol := hcol) (hc := hc) (low := low) (short := short) (data := data) (weak := weak) (unit := unit) (bridge := bridge)

#print axioms witnessed_point2752_36cCells_avg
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
variable {Dm : Finset ShrincsGolf.Query} (Lm : ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.Layout Dm)
    (Wm : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.Witness Dm)
    (hbm : _root_.Uniform2752.Reuse.Mask.NuBounds Lm Wm)
include Lm Wm hbm
variable {Msg C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (coin : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → Law C)
    (v : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Wide.Scan2754P.Input point2752) (adv : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Adv Salt Msg Answer) (n : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → ℕ)
    (Q : ℕ) (amount gap : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℝ≥0∞) (actual : ℝ≥0∞)

theorem witnessed_point2752_36cComparison_avg {qMean qFee : Reentry.Rates} {a dd : ℚ}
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
    (cmp : Comparison point2752 (_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) coin v adv n Q amount gap) (hi : Q-2 ≤ 2^127)
    (short : ∀ k, strong ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k) → Q-2 < 380688 →
      ∃ u, amount k - gap k ≤ ENNReal.ofReal (shortBill 6 (Q-2) u:ℝ))
    (weak : ∀ k, ¬strong ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k) → ∀ h : usable ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k),
      ∃ w t n, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
        2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41 ∧
        amount k - gap k ≤ ENNReal.ofReal (Wide.Scan2754P.weakBill point2752 h (Q-2) w t n:ℝ))
    (loss : expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact witnessed_point2752_36cComparison (keys := (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm))) (fail := (_root_.Uniform2752.Reuse.Mask.productFail Lm Wm))
    (law := _root_.Uniform2752.Reuse.Mask.law_installed Lm Wm hbm) (coin := coin) (v := v) (adv := adv) (n := n) (Q := Q) (amount := amount) (gap := gap) (actual := actual) (qMean := qMean) (qFee := qFee) (a := a) (dd := dd) (cellMean := cellMean) (cellFee := cellFee) (total := total) (hd := hd) (hm := hm) (hr := hr) (hh := hh) (quoteDiag := quoteDiag) (cellDiag := cellDiag) (c := c) (hcol := hcol) (hc := hc) (low := low) (cmp := cmp) (hi := hi) (short := short) (weak := weak) (loss := loss) (top := top)

#print axioms witnessed_point2752_36cComparison_avg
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
variable {Dm : Finset ShrincsGolf.Query} (Lm : ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.Layout Dm)
    (Wm : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.Witness Dm)
    (hbm : _root_.Uniform2752.Reuse.Mask.NuBounds Lm Wm)
include Lm Wm hbm
variable {Msg C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (coin : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → Law C)
    (v : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Wide.Scan2754P.Input point2752) (adv : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Adv Salt Msg Answer) (n : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → ℕ)
    (Q : ℕ) (amount gap : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℝ≥0∞) (actual : ℝ≥0∞)

theorem witnessed_point2752_36cComparisonTrue_avg {qMean qFee qFeeL : Reentry.Rates} {a aL dd : ℚ}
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
    (cmp : Comparison point2752 (_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) coin v adv n Q amount gap) (hi : Q-2 ≤ 2^127)
    (short : ∀ k, strong ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k) → Q-2 < 380688 →
      ∃ u, amount k - gap k ≤ ENNReal.ofReal (shortBill 6 (Q-2) u:ℝ))
    (weak : ∀ k, ¬strong ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k) → ∀ h : usable ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k),
      ∃ w t n, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
        2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41 ∧
        amount k - gap k ≤ ENNReal.ofReal (Wide.Scan2754P.weakBill point2752 h (Q-2) w t n:ℝ))
    (loss : expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact witnessed_point2752_36cComparisonTrue (keys := (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm))) (fail := (_root_.Uniform2752.Reuse.Mask.productFail Lm Wm))
    (law := _root_.Uniform2752.Reuse.Mask.law_installed Lm Wm hbm) (coin := coin) (v := v) (adv := adv) (n := n) (Q := Q) (amount := amount) (gap := gap) (actual := actual) (qMean := qMean) (qFee := qFee) (qFeeL := qFeeL) (a := a) (aL := aL) (dd := dd) (cellMean := cellMean) (cellFee := cellFee) (cellFeeL := cellFeeL) (total := total) (totalL := totalL) (hd := hd) (hm := hm) (hr := hr) (hrL := hrL) (hh := hh) (quoteDiag := quoteDiag) (cellDiag := cellDiag) (c := c) (hcol := hcol) (hc := hc) (low := low) (cmp := cmp) (hi := hi) (short := short) (weak := weak) (loss := loss) (top := top)

#print axioms witnessed_point2752_36cComparisonTrue_avg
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
variable {Dm : Finset ShrincsGolf.Query} (Lm : ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.Layout Dm)
    (Wm : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.Witness Dm)
    (hbm : _root_.Uniform2752.Reuse.Mask.NuBounds Lm Wm)
include Lm Wm hbm
variable {E : Type} [Fintype E] (ξ : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → Law E) (p : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → E → Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical.BasisP point2752) (Q : ℕ)
    (x : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → E → _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.Dispatch Q)
    (a : ∀ k e r H, (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.plan (x k) e).Retained ((p k e.1).scene ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k)).game r H)
    (amount gap raw : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℝ≥0∞) (b : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℚ) (actual : ℝ≥0∞)

theorem witnessed_point2752_36cRecords_avg (A : Set (Fin 3 × Fin 28))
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
    (env : ∀ k h, Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.Kept.EnvironmentP (ξ k) point2752 (p k) ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k) (x k) (a k) (amount k) (raw k) (b k) h)
    (debit : ∀ k, usable ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k) → ENNReal.ofReal (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.retryShare Q (b k) : ℝ) + raw k ≤ gap k)
    (other : ∀ k, ¬usable ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k) → amount k ≤ 1)
    (hi : Q-2 ≤ 2^127)
    (short : ∀ k, strong ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k) → Q-2 < 380688 →
      ∃ u, amount k - gap k ≤ ENNReal.ofReal (shortBill 6 (Q-2) u:ℝ))
    (weak : ∀ k, ¬strong ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k) → ∀ h : usable ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k),
      ∃ w t n, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
        2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41 ∧
        amount k - gap k ≤ ENNReal.ofReal (Wide.Scan2754P.weakBill point2752 h (Q-2) w t n:ℝ))
    (loss : expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact witnessed_point2752_36cRecords (keys := (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm))) (fail := (_root_.Uniform2752.Reuse.Mask.productFail Lm Wm))
    (law := _root_.Uniform2752.Reuse.Mask.law_installed Lm Wm hbm) (ξ := ξ) (p := p) (Q := Q) (x := x) (a := a) (amount := amount) (gap := gap) (raw := raw) (b := b) (actual := actual) (A := A) (D := D) (total := total) (hd := hd) (hm := hm) (hr := hr) (hh := hh) (c := c) (hcol := hcol) (hc := hc) (low := low) (env := env) (debit := debit) (other := other) (hi := hi) (short := short) (weak := weak) (loss := loss) (top := top)

#print axioms witnessed_point2752_36cRecords_avg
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
variable {Dm : Finset ShrincsGolf.Query} (Lm : ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.Layout Dm)
    (Wm : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.Witness Dm)
    (hbm : _root_.Uniform2752.Reuse.Mask.NuBounds Lm Wm)
include Lm Wm hbm
variable {E : Type} [Fintype E] (ξ : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → Law E) (p : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → E → Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical.BasisP point2752) (Q : ℕ)
    (x : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → E → _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.Dispatch Q)
    (a : ∀ k e r H, (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.plan (x k) e).Retained ((p k e.1).scene ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k)).game r H)
    (amount gap raw : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℝ≥0∞) (b : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℚ) (actual : ℝ≥0∞)

theorem witnessed_point2752_36cRecordsB_avg (A : Set (Fin 3 × Fin 28))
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
    (env : ∀ k h, Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.Kept.EnvironmentP (ξ k) point2752 (p k) ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k) (x k) (a k) (amount k) (raw k) (b k) h)
    (debit : ∀ k, usable ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k) → ENNReal.ofReal (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.retryShare Q (b k) : ℝ) + raw k ≤ gap k)
    (other : ∀ k, ¬usable ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k) → amount k ≤ 1)
    (hi : Q-2 ≤ 2^127)
    (short : ∀ k, strong ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k) → Q-2 < 380688 →
      ∃ u, amount k - gap k ≤ ENNReal.ofReal (shortBill 6 (Q-2) u:ℝ))
    (weak : ∀ k, ¬strong ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k) → ∀ h : usable ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k),
      ∃ w t n, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
        2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41 ∧
        amount k - gap k ≤ ENNReal.ofReal (Wide.Scan2754P.weakBill point2752 h (Q-2) w t n:ℝ))
    (loss : expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact witnessed_point2752_36cRecordsB (keys := (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm))) (fail := (_root_.Uniform2752.Reuse.Mask.productFail Lm Wm))
    (law := _root_.Uniform2752.Reuse.Mask.law_installed Lm Wm hbm) (ξ := ξ) (p := p) (Q := Q) (x := x) (a := a) (amount := amount) (gap := gap) (raw := raw) (b := b) (actual := actual) (A := A) (D := D) (total := total) (hd := hd) (hm := hm) (hr := hr) (hh := hh) (c := c) (hcol := hcol) (hc := hc) (low := low) (env := env) (debit := debit) (other := other) (hi := hi) (short := short) (weak := weak) (loss := loss) (top := top)

#print axioms witnessed_point2752_36cRecordsB_avg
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
variable {Dm : Finset ShrincsGolf.Query} (Lm : ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.Layout Dm)
    (Wm : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.Witness Dm)
    (hbm : _root_.Uniform2752.Reuse.Mask.NuBounds Lm Wm)
include Lm Wm hbm
variable {E : Type} [Fintype E] (ξ : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → Law E) (p : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → E → Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical.BasisP point2752) (Q : ℕ)
    (x : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → E → _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.Dispatch Q)
    (a : ∀ k e r H, (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.plan (x k) e).Retained ((p k e.1).scene ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k)).game r H)
    (amount gap raw : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℝ≥0∞) (b : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℚ) (actual : ℝ≥0∞)

theorem witnessed_point2752_36cRecordsGap_avg (A : Set (Fin 3 × Fin 28))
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
    (env : ∀ k h, Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.Kept.EnvironmentP (ξ k) point2752 (p k) ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k) (x k) (a k) (amount k) (raw k) (b k) h)
    (other : ∀ k, ¬usable ((_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) k) → amount k ≤ 1)
    (hi : Q-2 ≤ 2^127)
    (loss : expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) (gapOf (_root_.Uniform2752.Reuse.Mask.productFail Lm Wm) Q b raw) ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact witnessed_point2752_36cRecordsGap (keys := (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm))) (fail := (_root_.Uniform2752.Reuse.Mask.productFail Lm Wm))
    (law := _root_.Uniform2752.Reuse.Mask.law_installed Lm Wm hbm) (ξ := ξ) (p := p) (Q := Q) (x := x) (a := a) (amount := amount) (raw := raw) (b := b) (actual := actual) (A := A) (D := D) (total := total) (hd := hd) (hm := hm) (hr := hr) (hh := hh) (c := c) (hcol := hcol) (hc := hc) (low := low) (env := env) (other := other) (hi := hi) (loss := loss) (top := top)

#print axioms witnessed_point2752_36cRecordsGap_avg
end

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
