import Uniform2754FinalAveraged
import Uniform2754Menu
import Uniform2754TransportBottomDriverModel
import Uniform2754TransportBottomDriverTapePrice
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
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

#print axioms group_le
end Split
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
