import Alias29ColumnSignal
namespace Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Windows RateAudit Counter92 Finset
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open _root_.Alias29.TableRun
open Projection
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
variable {I : Type} [Fintype I] (μ : Law I)
def avg (r : I → ℝ≥0∞) := ∑ i, r i * ENNReal.ofReal (μ.wt i : ℝ)
variable {Msg D : Type} [DecidableEq Msg] [Fintype Msg] [Inhabited D]
 (g : Game D) (d : ProbComp (Option D)) (A : Adv Salt Msg D) (q L : Nat) (w : Row)
structure Reward (Msg D : Type) where
 hit : Disc Msg D → Prop
 fee : Disc Msg D → ℝ≥0∞
variable (R : Reward Msg D)
end
end Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
