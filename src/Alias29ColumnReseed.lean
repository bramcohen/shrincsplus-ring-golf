import Alias29ColumnEager
namespace Short2755.Primary.RootGame.Alias29.External.Experiment
open Windows RateAudit Finset Counter92 ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 17000
set_option exponentiation.threshold 10000
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.Contest ShrincsGolf
variable (ideal : Algorithms) (player : Player) (Q : ℕ) (D : Finset Query)
abbrev Seed := SecretKey × (D → Ans)
def original : ProbComp (Seed D) := do
 let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
 let x ← tableDraw D
 pure (sk,x)
abbrev Pay := Seed D → (Sites → Ans) → Ans → ℚ
variable (plan : Seed D → Column.Top.Plan Sites) (reward : Pay D)
end
end Short2755.Primary.RootGame.Alias29.External.Experiment
