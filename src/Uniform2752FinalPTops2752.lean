import Uniform2752FinalPTopsAvg
import Uniform2752MaskOwnerWitness
/-!
# The seven 2,752 tops at the concrete mask

The `*_avg` tops of `Uniform2752FinalPTopsAvg` at
* `L2752 D := fun _ => layoutDeep D`: the concrete 2,752 layout (`classes2752`: HT tips and joins,
  judge draws with the owner reading, owner places incl. ring unary; G of the math worker) with the
  owner fixed sets `F(p) = F₀(p) ∪ Dₚ` (`layoutWith deepAt`);
* `W2752 Ut Us Ub Uo ρ sk := wfull …`: UpperLaw §4.1's W* on the three upper rows and the owner test;
* `nuBounds2752 … fp := toNu nu … fp` (`FirstPasses.bounds` on the support, MaskRows).
The `law` of each top is `law_installed` at these, i.e. `law_rows`. The seven theorems are the
`*_avg` statements with `Lm`, `Wm`, `hbm` replaced by the above (renamed `*_2752`).

REMAINING NAMED INPUTS (beyond each top's own hypotheses, unchanged):
* `Ut`, `Us`, `Ub : RawTable → SecretKey → UpperRow …`: per row, the enablement, endpoint data
  and zero range of W*, with `enabled_hi`, `e_hi` (determined by the fixed set and the higher
  blocks: UpperLaw §4.2's induction on the signer).
* `Uo : RawTable → SecretKey → OwnerRow …`: the owner's physical bit, i.e. the isolated zero-base
  routine (`exitOne`, carry `t`, normalized block `nb`) with `t_hi`, `nb_F`.
* `fp : ∀ ρ ∈ support nu, FirstPasses (L2752 D) (W2752 … ρ)`: per row, sk, address and old table
  a `FirstPass` (`sp`, `short`, `pairs`, `carry`, `first`, `loss`): LocalRows §§4–5.
* Classifier soundness (a machine lemma, not a Layout field; used by the intended `Ut`, `Us`, `Ub`,
  `Uo` and `fp`): the signer's actual chain, HT3 and coefficient packets classify as the kinds
  of G (`.prf`, `.wotsChain`, layer-3 HT kinds, `.pkMerge`, `.pkRepeat0/1`), and its tips, joins,
  judge draws and owner packets as the block kinds of `classes2752`.
-/
namespace Uniform2752.Reuse.Mask
open Alias29.Shortage Alias29.Shortage.Keys
open ShrincsGolf Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open Short2755.Primary.RootGame.FitsCert
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option linter.constructorNameAsVariable false

/-- `FirstPasses.bounds` on the support of any ν. -/
def toNu {R : Type} (ν : ProbComp R) {D : Finset Query} (L : SecretKey → Layout D)
    (W : R → SecretKey → Witness D) (h : ∀ ρ ∈ support ν, FirstPasses L (W ρ)) :
    ∀ ρ ∈ support ν, Bounds L (W ρ) :=
  fun ρ hρ => (h ρ hρ).bounds

def L2752 (D : Finset Query) : SecretKey → Layout D := fun _ => layoutDeep D

def W2752 {D : Finset Query}
    (Ut : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : Alias29.U2754.Images.RawTable → SecretKey → OwnerRow (layoutDeep D)) :
    Alias29.U2754.Images.RawTable → SecretKey → Witness D :=
  fun ρ sk => wfull (layoutDeep D) (Ut ρ sk) (Us ρ sk) (Ub ρ sk) (Uo ρ sk)

def nuBounds2752 {D : Finset Query}
    (Ut : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : Alias29.U2754.Images.RawTable → SecretKey → OwnerRow (layoutDeep D))
    (fp : ∀ ρ ∈ support nu, FirstPasses (L2752 D) (W2752 Ut Us Ub Uo ρ)) :
    NuBounds (L2752 D) (W2752 Ut Us Ub Uo) :=
  toNu nu (L2752 D) (W2752 Ut Us Ub Uo) fp

/-- The key law at the concrete mask. -/
theorem law2752 {D : Finset Query}
    (Ut : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : Alias29.U2754.Images.RawTable → SecretKey → OwnerRow (layoutDeep D))
    (fp : ∀ ρ ∈ support nu, FirstPasses (L2752 D) (W2752 Ut Us Ub Uo ρ)) :
    Short2755.Primary.RootGame.CellChoice.Build.KeyTail.Laws
      (avgKeys nu (Short2755.Primary.RootGame.Alias29.External.Experiment.original D))
      (productFail (L2752 D) (W2752 Ut Us Ub Uo)) :=
  law_installed (L2752 D) (W2752 Ut Us Ub Uo) (nuBounds2752 Ut Us Ub Uo fp)

#print axioms nuBounds2752
#print axioms law2752
end
end Uniform2752.Reuse.Mask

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
variable {Dm : Finset ShrincsGolf.Query}
    (Ut : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).top (_root_.Uniform2752.Reuse.Mask.upperHiTop (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Us : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).suffix (_root_.Uniform2752.Reuse.Mask.upperHiSuffix (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Ub : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).branch (_root_.Uniform2752.Reuse.Mask.upperHiBranch (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Uo : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.OwnerRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm))
    (fp : ∀ ρ ∈ support _root_.Uniform2752.Reuse.Mask.nu, _root_.Uniform2752.Reuse.Mask.FirstPasses (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo ρ))
include Ut Us Ub Uo fp
variable {Msg C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (P : _root_.Alias29.U2754.DigestP.Point)
    (coin : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → Law C)
    (v : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Wide.Scan2754P.Input P) (adv : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Adv Salt Msg Answer) (n : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → ℕ)
    (Q : ℕ) (amount gap : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℝ≥0∞) (actual : ℝ≥0∞)

theorem underAverage_2752 {H : ℕ} (hE : MeanCapEnds H) (hS : EndSmaller H) (hK : InScanH H P)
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
    (c : Comparison P (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) coin v adv n Q amount gap)
    (loss : expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact underAverage (keys := (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm))) (fail := (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)))
    (law := _root_.Uniform2752.Reuse.Mask.law_installed (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo) (_root_.Uniform2752.Reuse.Mask.nuBounds2752 Ut Us Ub Uo fp)) (P := P) (coin := coin) (v := v) (adv := adv) (n := n) (Q := Q) (amount := amount) (gap := gap) (actual := actual) (H := H) (hE := hE) (hS := hS) (hK := hK) (cap := cap) (heavy := heavy) (lin := lin) (R := R) (hv := hv) (R0 := R0) (aL := aL) (dL := dL) (L := L) (total := total) (hd := hd) (mean := mean) (regular := regular) (high := high) (d := d) (B := B) (F := F) (hF := hF) (low := low) (hi := hi) (hn := hn) (c := c) (loss := loss) (top := top)

#print axioms underAverage_2752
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
variable {Dm : Finset ShrincsGolf.Query}
    (Ut : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).top (_root_.Uniform2752.Reuse.Mask.upperHiTop (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Us : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).suffix (_root_.Uniform2752.Reuse.Mask.upperHiSuffix (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Ub : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).branch (_root_.Uniform2752.Reuse.Mask.upperHiBranch (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Uo : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.OwnerRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm))
    (fp : ∀ ρ ∈ support _root_.Uniform2752.Reuse.Mask.nu, _root_.Uniform2752.Reuse.Mask.FirstPasses (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo ρ))
include Ut Us Ub Uo fp
variable  (pay : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)

theorem witnessed_point2752_36cCells_2752 {qMean qFee : Reentry.Rates} {a dd : ℚ}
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
    (short : ∀ k, strong ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k) → Q-2 < 380688 →
      ∃ u, pay k ≤ ENNReal.ofReal (shortBill 6 (Q-2) u:ℝ))
    (data : ∀ k, strong ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k) → 380688 ≤ Q-2 →
      ∃ (J : Type) (_ : Fintype J) (Msg : Type) (_ : Fintype Msg) (_ : DecidableEq Msg)
        (ν : Law J) (u : J → Spec point2752) (adv : J → Adv Salt Msg Answer) (w : Row) (r : ℚ),
        (w,r) ∈ AllRows.rows ∧ (w.lo ≤ Q-2 ∨ w = tightG) ∧ w ∈ tightTable ∧ Q-2 ≤ w.hi ∧
        pay k ≤ Stopped.splitRisk ν (fun j => Spec.game (u j)) adv (Q-2))
    (weak : ∀ k, ¬strong ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k) → ∀ h : usable ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k),
      ∃ w t n, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
        2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41 ∧
        pay k ≤ ENNReal.ofReal (Wide.Scan2754P.weakBill point2752 h (Q-2) w t n:ℝ))
    (unit : ∀ k, ¬usable ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k) → pay k ≤ 1)
    (bridge : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      (expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) pay + ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact witnessed_point2752_36cCells (keys := (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm))) (fail := (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)))
    (law := _root_.Uniform2752.Reuse.Mask.law_installed (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo) (_root_.Uniform2752.Reuse.Mask.nuBounds2752 Ut Us Ub Uo fp)) (pay := pay) (Q := Q) (actual := actual) (qMean := qMean) (qFee := qFee) (a := a) (dd := dd) (cellMean := cellMean) (cellFee := cellFee) (total := total) (hd := hd) (hm := hm) (hr := hr) (hh := hh) (quoteDiag := quoteDiag) (cellDiag := cellDiag) (c := c) (hcol := hcol) (hc := hc) (low := low) (short := short) (data := data) (weak := weak) (unit := unit) (bridge := bridge)

#print axioms witnessed_point2752_36cCells_2752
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
variable {Dm : Finset ShrincsGolf.Query}
    (Ut : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).top (_root_.Uniform2752.Reuse.Mask.upperHiTop (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Us : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).suffix (_root_.Uniform2752.Reuse.Mask.upperHiSuffix (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Ub : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).branch (_root_.Uniform2752.Reuse.Mask.upperHiBranch (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Uo : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.OwnerRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm))
    (fp : ∀ ρ ∈ support _root_.Uniform2752.Reuse.Mask.nu, _root_.Uniform2752.Reuse.Mask.FirstPasses (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo ρ))
include Ut Us Ub Uo fp
variable {Msg C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (coin : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → Law C)
    (v : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Wide.Scan2754P.Input point2752) (adv : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Adv Salt Msg Answer) (n : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → ℕ)
    (Q : ℕ) (amount gap : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℝ≥0∞) (actual : ℝ≥0∞)

theorem witnessed_point2752_36cComparison_2752 {qMean qFee : Reentry.Rates} {a dd : ℚ}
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
    (cmp : Comparison point2752 (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) coin v adv n Q amount gap) (hi : Q-2 ≤ 2^127)
    (short : ∀ k, strong ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k) → Q-2 < 380688 →
      ∃ u, amount k - gap k ≤ ENNReal.ofReal (shortBill 6 (Q-2) u:ℝ))
    (weak : ∀ k, ¬strong ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k) → ∀ h : usable ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k),
      ∃ w t n, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
        2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41 ∧
        amount k - gap k ≤ ENNReal.ofReal (Wide.Scan2754P.weakBill point2752 h (Q-2) w t n:ℝ))
    (loss : expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact witnessed_point2752_36cComparison (keys := (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm))) (fail := (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)))
    (law := _root_.Uniform2752.Reuse.Mask.law_installed (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo) (_root_.Uniform2752.Reuse.Mask.nuBounds2752 Ut Us Ub Uo fp)) (coin := coin) (v := v) (adv := adv) (n := n) (Q := Q) (amount := amount) (gap := gap) (actual := actual) (qMean := qMean) (qFee := qFee) (a := a) (dd := dd) (cellMean := cellMean) (cellFee := cellFee) (total := total) (hd := hd) (hm := hm) (hr := hr) (hh := hh) (quoteDiag := quoteDiag) (cellDiag := cellDiag) (c := c) (hcol := hcol) (hc := hc) (low := low) (cmp := cmp) (hi := hi) (short := short) (weak := weak) (loss := loss) (top := top)

#print axioms witnessed_point2752_36cComparison_2752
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
variable {Dm : Finset ShrincsGolf.Query}
    (Ut : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).top (_root_.Uniform2752.Reuse.Mask.upperHiTop (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Us : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).suffix (_root_.Uniform2752.Reuse.Mask.upperHiSuffix (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Ub : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).branch (_root_.Uniform2752.Reuse.Mask.upperHiBranch (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Uo : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.OwnerRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm))
    (fp : ∀ ρ ∈ support _root_.Uniform2752.Reuse.Mask.nu, _root_.Uniform2752.Reuse.Mask.FirstPasses (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo ρ))
include Ut Us Ub Uo fp
variable {Msg C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (coin : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → Law C)
    (v : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Wide.Scan2754P.Input point2752) (adv : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Adv Salt Msg Answer) (n : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → ℕ)
    (Q : ℕ) (amount gap : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℝ≥0∞) (actual : ℝ≥0∞)

theorem witnessed_point2752_36cComparisonTrue_2752 {qMean qFee qFeeL : Reentry.Rates} {a aL dd : ℚ}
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
    (cmp : Comparison point2752 (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) coin v adv n Q amount gap) (hi : Q-2 ≤ 2^127)
    (short : ∀ k, strong ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k) → Q-2 < 380688 →
      ∃ u, amount k - gap k ≤ ENNReal.ofReal (shortBill 6 (Q-2) u:ℝ))
    (weak : ∀ k, ¬strong ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k) → ∀ h : usable ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k),
      ∃ w t n, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
        2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41 ∧
        amount k - gap k ≤ ENNReal.ofReal (Wide.Scan2754P.weakBill point2752 h (Q-2) w t n:ℝ))
    (loss : expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact witnessed_point2752_36cComparisonTrue (keys := (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm))) (fail := (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)))
    (law := _root_.Uniform2752.Reuse.Mask.law_installed (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo) (_root_.Uniform2752.Reuse.Mask.nuBounds2752 Ut Us Ub Uo fp)) (coin := coin) (v := v) (adv := adv) (n := n) (Q := Q) (amount := amount) (gap := gap) (actual := actual) (qMean := qMean) (qFee := qFee) (qFeeL := qFeeL) (a := a) (aL := aL) (dd := dd) (cellMean := cellMean) (cellFee := cellFee) (cellFeeL := cellFeeL) (total := total) (totalL := totalL) (hd := hd) (hm := hm) (hr := hr) (hrL := hrL) (hh := hh) (quoteDiag := quoteDiag) (cellDiag := cellDiag) (c := c) (hcol := hcol) (hc := hc) (low := low) (cmp := cmp) (hi := hi) (short := short) (weak := weak) (loss := loss) (top := top)

#print axioms witnessed_point2752_36cComparisonTrue_2752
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
variable {Dm : Finset ShrincsGolf.Query}
    (Ut : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).top (_root_.Uniform2752.Reuse.Mask.upperHiTop (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Us : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).suffix (_root_.Uniform2752.Reuse.Mask.upperHiSuffix (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Ub : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).branch (_root_.Uniform2752.Reuse.Mask.upperHiBranch (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Uo : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.OwnerRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm))
    (fp : ∀ ρ ∈ support _root_.Uniform2752.Reuse.Mask.nu, _root_.Uniform2752.Reuse.Mask.FirstPasses (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo ρ))
include Ut Us Ub Uo fp
variable {E : Type} [Fintype E] (ξ : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → Law E) (p : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → E → Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical.BasisP point2752) (Q : ℕ)
    (x : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → E → _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.Dispatch Q)
    (a : ∀ k e r H, (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.plan (x k) e).Retained ((p k e.1).scene ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k)).game r H)
    (amount gap raw : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℝ≥0∞) (b : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℚ) (actual : ℝ≥0∞)

theorem witnessed_point2752_36cRecords_2752 (A : Set (Fin 3 × Fin 28))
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
    (env : ∀ k h, Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.Kept.EnvironmentP (ξ k) point2752 (p k) ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k) (x k) (a k) (amount k) (raw k) (b k) h)
    (debit : ∀ k, usable ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k) → ENNReal.ofReal (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.retryShare Q (b k) : ℝ) + raw k ≤ gap k)
    (other : ∀ k, ¬usable ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k) → amount k ≤ 1)
    (hi : Q-2 ≤ 2^127)
    (short : ∀ k, strong ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k) → Q-2 < 380688 →
      ∃ u, amount k - gap k ≤ ENNReal.ofReal (shortBill 6 (Q-2) u:ℝ))
    (weak : ∀ k, ¬strong ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k) → ∀ h : usable ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k),
      ∃ w t n, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
        2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41 ∧
        amount k - gap k ≤ ENNReal.ofReal (Wide.Scan2754P.weakBill point2752 h (Q-2) w t n:ℝ))
    (loss : expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact witnessed_point2752_36cRecords (keys := (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm))) (fail := (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)))
    (law := _root_.Uniform2752.Reuse.Mask.law_installed (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo) (_root_.Uniform2752.Reuse.Mask.nuBounds2752 Ut Us Ub Uo fp)) (ξ := ξ) (p := p) (Q := Q) (x := x) (a := a) (amount := amount) (gap := gap) (raw := raw) (b := b) (actual := actual) (A := A) (D := D) (total := total) (hd := hd) (hm := hm) (hr := hr) (hh := hh) (c := c) (hcol := hcol) (hc := hc) (low := low) (env := env) (debit := debit) (other := other) (hi := hi) (short := short) (weak := weak) (loss := loss) (top := top)

#print axioms witnessed_point2752_36cRecords_2752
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
variable {Dm : Finset ShrincsGolf.Query}
    (Ut : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).top (_root_.Uniform2752.Reuse.Mask.upperHiTop (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Us : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).suffix (_root_.Uniform2752.Reuse.Mask.upperHiSuffix (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Ub : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).branch (_root_.Uniform2752.Reuse.Mask.upperHiBranch (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Uo : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.OwnerRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm))
    (fp : ∀ ρ ∈ support _root_.Uniform2752.Reuse.Mask.nu, _root_.Uniform2752.Reuse.Mask.FirstPasses (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo ρ))
include Ut Us Ub Uo fp
variable {E : Type} [Fintype E] (ξ : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → Law E) (p : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → E → Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical.BasisP point2752) (Q : ℕ)
    (x : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → E → _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.Dispatch Q)
    (a : ∀ k e r H, (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.plan (x k) e).Retained ((p k e.1).scene ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k)).game r H)
    (amount gap raw : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℝ≥0∞) (b : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℚ) (actual : ℝ≥0∞)

theorem witnessed_point2752_36cRecordsB_2752 (A : Set (Fin 3 × Fin 28))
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
    (env : ∀ k h, Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.Kept.EnvironmentP (ξ k) point2752 (p k) ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k) (x k) (a k) (amount k) (raw k) (b k) h)
    (debit : ∀ k, usable ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k) → ENNReal.ofReal (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.retryShare Q (b k) : ℝ) + raw k ≤ gap k)
    (other : ∀ k, ¬usable ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k) → amount k ≤ 1)
    (hi : Q-2 ≤ 2^127)
    (short : ∀ k, strong ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k) → Q-2 < 380688 →
      ∃ u, amount k - gap k ≤ ENNReal.ofReal (shortBill 6 (Q-2) u:ℝ))
    (weak : ∀ k, ¬strong ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k) → ∀ h : usable ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k),
      ∃ w t n, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
        2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41 ∧
        amount k - gap k ≤ ENNReal.ofReal (Wide.Scan2754P.weakBill point2752 h (Q-2) w t n:ℝ))
    (loss : expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact witnessed_point2752_36cRecordsB (keys := (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm))) (fail := (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)))
    (law := _root_.Uniform2752.Reuse.Mask.law_installed (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo) (_root_.Uniform2752.Reuse.Mask.nuBounds2752 Ut Us Ub Uo fp)) (ξ := ξ) (p := p) (Q := Q) (x := x) (a := a) (amount := amount) (gap := gap) (raw := raw) (b := b) (actual := actual) (A := A) (D := D) (total := total) (hd := hd) (hm := hm) (hr := hr) (hh := hh) (c := c) (hcol := hcol) (hc := hc) (low := low) (env := env) (debit := debit) (other := other) (hi := hi) (short := short) (weak := weak) (loss := loss) (top := top)

#print axioms witnessed_point2752_36cRecordsB_2752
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
variable {Dm : Finset ShrincsGolf.Query}
    (Ut : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).top (_root_.Uniform2752.Reuse.Mask.upperHiTop (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Us : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).suffix (_root_.Uniform2752.Reuse.Mask.upperHiSuffix (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Ub : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).branch (_root_.Uniform2752.Reuse.Mask.upperHiBranch (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Uo : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.OwnerRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm))
    (fp : ∀ ρ ∈ support _root_.Uniform2752.Reuse.Mask.nu, _root_.Uniform2752.Reuse.Mask.FirstPasses (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo ρ))
include Ut Us Ub Uo fp
variable {E : Type} [Fintype E] (ξ : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → Law E) (p : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → E → Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical.BasisP point2752) (Q : ℕ)
    (x : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → E → _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services.Dispatch Q)
    (a : ∀ k e r H, (Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.plan (x k) e).Retained ((p k e.1).scene ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k)).game r H)
    (amount gap raw : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℝ≥0∞) (b : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℚ) (actual : ℝ≥0∞)

theorem witnessed_point2752_36cRecordsGap_2752 (A : Set (Fin 3 × Fin 28))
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
    (env : ∀ k h, Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh.Kept.EnvironmentP (ξ k) point2752 (p k) ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k) (x k) (a k) (amount k) (raw k) (b k) h)
    (other : ∀ k, ¬usable ((_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) k) → amount k ≤ 1)
    (hi : Q-2 ≤ 2^127)
    (loss : expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) (gapOf (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)) Q b raw) ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact witnessed_point2752_36cRecordsGap (keys := (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm))) (fail := (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo)))
    (law := _root_.Uniform2752.Reuse.Mask.law_installed (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo) (_root_.Uniform2752.Reuse.Mask.nuBounds2752 Ut Us Ub Uo fp)) (ξ := ξ) (p := p) (Q := Q) (x := x) (a := a) (amount := amount) (raw := raw) (b := b) (actual := actual) (A := A) (D := D) (total := total) (hd := hd) (hm := hm) (hr := hr) (hh := hh) (c := c) (hcol := hcol) (hc := hc) (low := low) (env := env) (other := other) (hi := hi) (loss := loss) (top := top)

#print axioms witnessed_point2752_36cRecordsGap_2752
end

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
