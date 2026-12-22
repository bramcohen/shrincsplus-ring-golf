import Alias29ColumnReseed
import Alias29ColumnDice

/-! UNTESTED. For the ideal `machinePrograms candidate` the routed payoff of `Alias29ColumnReseed` on the installed hash is the expected value of the actual
gated win indicator over the coins, through `Projection.diceEV`. `Q` and all the random coins stay explicit; nothing is clipped or interchanged. -/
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
open _root_.Alias29.Contest _root_.Alias29.Images ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Projection

variable (player : Player) (Q : ℕ) (D : Finset Query)

/-- UNTESTED. The routed payoff, as an extended real, is the expected gated win indicator of the coins of the program on the installed hash. -/
theorem routed_eq_dice (order : Order D) (z : Seed D) (v : Sites → Ans) (y : Ans) :
    ENNReal.ofReal (routed (machinePrograms candidate) player Q D order z v y : ℝ) =
      expectedValue (dice player z.1) (fun tp => ind (succeeds player z.1 Q
        (extend D ∅ ((order.root z.1).install ((order.left z.1).install z.2 v) (fun _ => y))) tp)) := by
  unfold routed
  exact diceEV player z.1 Q _

#print axioms routed_eq_dice
end
end Short2755.Primary.RootGame.Alias29.External.Experiment
