import Uniform2754TransportBottomDriverMiddleGroups
import Uniform2754TransportBottomDriverMiddleMap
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
#print axioms indexed_le
end Split
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
