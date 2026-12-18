import Alias29ColumnCheckOk

namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 130000
set_option maxRecDepth 1700
set_option exponentiation.threshold 10000
variable (h : Hash) (tp : Coins) (sk : SecretKey) {α β : Type}
open Experiment
variable (a : Player) (Q : ℕ) (pk : PublicKey)
theorem resolved (x : (Option Submit × Log) × ℕ × ℕ)
    (ok : (meter h tp (resolve pk x.1) x.2.1 x.2.2).1 = true ∧
      (meter h tp (resolve pk x.1) x.2.1 x.2.2).2.1 ≤ Q) : Closed h Q pk x := by
  rcases x with ⟨⟨_|v,log⟩,u,i⟩
  · simp only [resolve,meter_return,Bool.false_eq_true,false_and] at ok
  unfold Closed
  refine ⟨v,rfl,?_⟩
  exact check_ok (machinePrograms candidate) h tp pk v log u i Q ok
#print axioms resolved
end
end Short2755.Primary.RootGame.Alias29.External.Projection
