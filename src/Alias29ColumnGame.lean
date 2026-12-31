import Alias29ColumnKernel
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset
open Counter92 (Salt)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open _root_.Alias29.Digest Batch
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail
variable {B : Type} [Fintype B] {g : Load.Grid B} {c : Load.Charges}
 {x : Load.TableLaw g} {y : Load.HighLaw c} {a d : ℚ} (L : Ledger x y a d)
variable {Msg : Type} [Fintype Msg] [DecidableEq Msg]
variable {K : Type} (keys : ProbComp K) (f : K → Failures) (u : K → Key)
 (adv : K → Adv Salt Msg Answer) (q n : ℕ)
open Refined (reducedTier)
open Alt131.Bucket
open _root_.Alias29.Shortage (Ans)
open ShrincsGolfCandidate.CodeW
abbrev entries (J : Type) [Fintype J] : Fintype (J → Ans) := inferInstance
local instance : Fintype (Sites → Ans) := entries Sites
variable {I : Type} (lower : K → ProbComp I) (plan : I → Column.Top.Plan Sites)
 (reward : I → (Sites → Ans) → Ans → ℚ)
 (nn : ∀ i x y, 0 ≤ reward i x y)
include nn in
include nn L in
end
end Short2755.Primary.RootGame.Alias29.External
