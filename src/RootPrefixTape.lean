import RootEarlyBatch
import RootEarlyBind
import RootCountSingle
import RootFitsModel
import RootFitsLayout
namespace Short2755.Primary.RootGame.Counter92
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset CountCert
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv sampleList sampleList_append ev_congr_S ev_const)
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 10000
variable {D J : Type} [Fintype J] [DecidableEq J]
 (ρ : Law J) (dist : ProbComp D) (read : D → J × Choice) (j : J)
theorem takeLaw (l q : ℕ) (f : List D → ℝ≥0∞) :
  expectedValue (sampleList dist l) (fun b => f (b.take q)) =
   expectedValue (sampleList dist (min q l)) f := by
 induction l generalizing q f with
 | zero => simp [sampleList]
 | succ n ih =>
   cases q with
   | zero => simp only [List.take_zero,ev_const,Nat.zero_min,sampleList,expectedValue_pure]
   | succ q =>
     rw [show min (q+1) (n+1) = min q n + 1 by omega]
     simp only [sampleList,expectedValue_bind,expectedValue_pure,List.take_succ_cons]
     exact congrArg (expectedValue dist) (funext fun x => ih q (fun t => f (x::t)))
variable {Msg : Type} [Fintype Msg] [DecidableEq Msg]
 (T : ℕ) (acc oth : ProbComp Bool) (adv : Adv Salt Msg D) (q l m : ℕ)
end
end Short2755.Primary.RootGame.Counter92
