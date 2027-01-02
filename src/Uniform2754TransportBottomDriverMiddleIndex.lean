import Uniform2754TransportBottomDriverModel
import Uniform2754FinalAveraged
import Uniform2754Menu
import Uniform2754TransportBottomDriverTapePrice
import Uniform2754TransportBottomDriverMiddleBlock
import Uniform2754TransportBottomDriverMiddleMap
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
noncomputable section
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
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
variable {Msg K C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (keys : ProbComp K) (fail : K → Failures) (coin : K → Law C)
    (v : K → C → Input) (adv : K → C → Adv Salt Msg Answer) (n : K → C → ℕ)
    (Q : ℕ) (amount gap : K → ℝ≥0∞) (actual : ℝ≥0∞)


open _root_.Uniform2754.Compiler.Tape (Model)

variable {I : Type} [Fintype I] (μ : K → Law I) (b : K → I → _root_.Uniform2754.Compiler.Tape.Model Q)

def tableCost (k : K) := (μ k).ev fun i => (b k i).amount
def baselineCost (k : K) := (μ k).ev fun i => (b k i).charge

theorem table_bound (k : K) :
    tableCost Q μ b k ≤ baselineCost Q μ b k :=
  RootGame.mono (μ k) (fun i => (b k i).under)

omit [Fintype Msg] in
theorem comparison_of_physical
    (decomp : ∀ k, amount k ≤ ENNReal.ofReal (tableCost Q μ b k : ℝ) + gap k)
    (main : ∀ L, Stopped.permitted (Q-2) L → ∀ w k (h : strong (fail k)),
      baselineCost Q μ b k ≤ mainCost fail coin v adv Q k h L w)
    (rare : ∀ w k, ¬strong (fail k) → ∀ h : usable (fail k),
      baselineCost Q μ b k ≤ rareCost fail coin v adv n Q k h w)
    (other : ∀ k, ¬usable (fail k) → amount k ≤ 1) :
    Comparison fail coin v adv n Q amount gap := by
  have pass (k : K) (x : ℚ) (h : baselineCost Q μ b k ≤ x) :
      amount k ≤ ENNReal.ofReal (x:ℝ) + gap k :=
    (decomp k).trans (add_le_add (ENNReal.ofReal_le_ofReal
      (Rat.cast_le.mpr ((table_bound Q μ b k).trans h))) le_rfl)
  exact ⟨fun L hl w k h => pass k _ (main L hl w k h),
    fun w k ns h => pass k _ (rare w k ns h),other⟩
end
noncomputable section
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
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
namespace Split
open _root_.Alias29.TableRun Projection
open Stopped.Reader (avg avg_mono avg_nonneg tables Reward Ready quote_ev)
variable {Msg C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (ν : Law C) (g : C → Game Answer) (A : C → Adv Salt Msg Answer)
    (q L : ℕ) (w : Row) (amount : ℚ)

structure Groups where
  J : Type
  finite : Fintype J
  outer : @Law J finite
  inner : J → Law C
  ix : J → C → C
  separate : ∀ f : C → ℚ, ν.ev f = outer.ev (fun j => (inner j).ev (fun i => f (ix j i)))
  game : J → Game Answer
  same : ∀ j i, g (ix j i) = game j
  dist : J → ProbComp (Option Answer)
  law : ∀ j, 𝒮[accDist (config (game j))] = 𝒮[dist j]
  rewards : J → C → Reward Msg Answer
  ready : ∀ j, Ready (inner j) (game j) (A ∘ ix j) q L w (rewards j)
  covered : ENNReal.ofReal (amount:ℝ) ≤ @avg J finite outer (fun j =>
    avg (inner j) (fun i => tables (game j) (dist j) (A (ix j i)) q L (rewards j i)))

omit [Fintype Msg] in
theorem nonneg (u : Game Answer) (a : Adv Salt Msg Answer) :
    0 ≤ quote q u a L w := by
  refine sum_nonneg fun i _ => mul_nonneg ((sample u a q L w).law.pos i) ?_
  let t := (sample u a q L w).out i
  have b := rates u (t.1++t.2.1)
  exact add_nonneg (Stopped.bounds b.1 b.2.1 q).1 (leaveNN _ _ _ _ _ _)

theorem group_le (p : Groups ν g A q L w amount) :
    amount ≤ ν.ev (fun i => quote q (g i) (A i) L w) := by
  let := p.finite
  let f := fun i => quote q (g i) (A i) L w
  have pos (i) : 0 ≤ f i := nonneg q L w _ _
  have all : 0 ≤ ν.ev f := sum_nonneg fun i _ => mul_nonneg (ν.pos i) (pos i)
  have bound : ENNReal.ofReal (amount:ℝ) ≤ ENNReal.ofReal (ν.ev f:ℝ) := by
    rw [p.separate,←avg_nonneg p.outer (fun j => (p.inner j).ev fun i => f (p.ix j i)) (fun j => sum_nonneg
      (fun i _ => mul_nonneg ((p.inner j).pos i) (pos (p.ix j i))))]
    refine p.covered.trans (avg_mono _ ?_)
    intro j
    simp only [f,p.same]
    exact quote_ev (p.inner j) (p.game j) (p.dist j) (A ∘ p.ix j) q L w
      (p.rewards j) (p.law j) (p.ready j)
  exact Rat.cast_le.mp ((ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr all)).mp bound)

end Split
end
noncomputable section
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
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
namespace Split
open _root_.Alias29.TableRun Projection
open Stopped.Reader (avg avg_mono avg_nonneg tables Reward Ready quote_ev)
open ShrincsGolf (Message)
open _root_.Uniform2754.Compiler (Tape)
open _root_.Uniform2754.Compiler.Tape (MiddleBlock fair)
variable {C : Type} [Fintype C]
    (ν : Law C) (g : C → Game Answer) (A : C → Adv Salt Message Answer)
    (q L : ℕ) (w : Row) (amount : ℚ)

structure MiddleGroups where
  J : Type
  finite : Fintype J
  outer : @Law J finite
  block : J → MiddleBlock q L w
  ix : J → Tape q → C
  separate : ∀ f : C → ℚ, ν.ev f = outer.ev (fun j => (fair q).ev (fun t => f (ix j t)))
  same : ∀ j t, g (ix j t) = (block j).game
  driver : ∀ j t, A (ix j t) = (block j).player t
  covered : ENNReal.ofReal (amount:ℝ) ≤ @avg J finite outer (fun j => (block j).tableBill)

theorem middle_group_le (p : MiddleGroups ν g A q L w amount) :
    amount ≤ ν.ev (fun i => quote q (g i) (A i) L w) := by
  let := p.finite
  let f := fun i => quote q (g i) (A i) L w
  have pos (i) : 0 ≤ f i := nonneg q L w _ _
  have all : 0 ≤ ν.ev f := sum_nonneg fun i _ => mul_nonneg (ν.pos i) (pos i)
  have bound : ENNReal.ofReal (amount:ℝ) ≤ ENNReal.ofReal (ν.ev f:ℝ) := by
    rw [p.separate,←avg_nonneg p.outer (fun j => (fair q).ev fun i => f (p.ix j i)) (fun j => sum_nonneg
      (fun i _ => mul_nonneg ((fair q).pos i) (pos (p.ix j i))))]
    refine p.covered.trans (avg_mono _ ?_)
    intro j
    rw [←avg_nonneg (fair q) (fun t => f (p.ix j t)) (fun t => pos _)]
    simp only [f,p.same,p.driver]
    exact (p.block j).charged_le
  exact Rat.cast_le.mp ((ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr all)).mp bound)

end Split
end
noncomputable section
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
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
namespace Split
open _root_.Alias29.TableRun Projection
open Stopped.Reader (avg avg_mono avg_nonneg tables Reward Ready quote_ev)
open ShrincsGolf (Message)
open _root_.Uniform2754.Compiler (Tape)
open _root_.Uniform2754.Compiler.Tape (MiddleBlock fair)
variable {C : Type} [Fintype C]
    (ν : Law C) (g : C → Game Answer) (A : C → Adv Salt Message Answer)
    (Q L : ℕ) (w : Row)

open _root_.Uniform2754.Compiler.Tape (Model Matched Test meanOf coveredPart otherPart billMap covered_nn matched_le mean_parts)
open _root_.Uniform2754.Menu.Transport (Table)
variable {I : Type} [Fintype I] (μ : Law I) (b : I → _root_.Uniform2754.Compiler.Tape.Model Q) (side : ℚ)
structure IndexGroups where
  J : Type
  finite : Fintype J
  outer : @Law J finite
  block : J → MiddleBlock (Q-2) L w
  ix : J → _root_.Uniform2754.Compiler.Tape (Q-2) → C
  separate : ∀ f : C → ℚ, ν.ev f = outer.ev (fun j => (fair (Q-2)).ev (fun t => f (ix j t)))
  same : ∀ j t, g (ix j t) = (block j).game
  driver : ∀ j t, A (ix j t) = (block j).player t
  tag : I → Table → _root_.Uniform2754.Compiler.Tape (Q-2) → Prop
  pick : J → Starts → DigTab → Option (I × Table)
  matched : ∀ j, Matched b tag (block j) (pick j)
  reindex : ∀ f : Test I Q, (∀ i T t, 0 ≤ f i T t) →
    ENNReal.ofReal (meanOf μ b f:ℝ) ≤ @avg J finite outer (fun j => billMap (block j) (pick j) f)
  residual : meanOf μ b (otherPart b tag) ≤ side

theorem indexed_le (p : IndexGroups ν g A Q L w μ b side) :
    μ.ev (fun i => (b i).charge) - side ≤ ν.ev (fun i => quote (Q-2) (g i) (A i) L w) := by
  letI := p.finite
  refine middle_group_le _ _ _ _ _ _ _ ⟨p.J,p.finite,p.outer,p.block,p.ix,p.separate,p.same,p.driver,?_⟩
  refine le_trans ?_ ((p.reindex _ (covered_nn b p.tag)).trans (avg_mono _ (fun j => matched_le _ _ _ _ (p.matched j))))
  apply ENNReal.ofReal_le_ofReal
  apply Rat.cast_le.mpr
  rw [mean_parts μ b p.tag]
  exact sub_le_iff_le_add.mpr (add_le_add le_rfl p.residual)
end Split
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
