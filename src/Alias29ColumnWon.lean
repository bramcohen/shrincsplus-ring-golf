import Alias29ColumnCheckOk
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal Classical
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 130000
set_option maxRecDepth 1700
section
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

variable (h : Hash) (tp : Coins) (sk : SecretKey) {α β : Type}
open Experiment
variable (a : Player) (Q : ℕ) (pk : PublicKey)
theorem won (kg : evalWithAnswerFn h (machinePrograms candidate .keygen sk) = some pk)
    (ok : succeeds a sk Q h tp) : Closed h Q pk (acted h tp sk a pk) := by
  unfold succeeds whole wins after at ok
  rw [metered,meter_bind,meter_hash,kg] at ok
  simp only [Nat.zero_add] at ok
  have eq : meter h tp (_root_.Alias29.Contest.interact (machinePrograms candidate) sk a pk)
      (charge h sk) 0 = acted h tp sk a pk := scripted_eq h tp sk (a pk) _ _
  change (meter h tp ((_root_.Alias29.Contest.interact (machinePrograms candidate) sk a pk) >>= resolve pk) (charge h sk) 0).1 = true ∧
    (meter h tp ((_root_.Alias29.Contest.interact (machinePrograms candidate) sk a pk) >>= resolve pk) (charge h sk) 0).2.1 ≤ Q at ok
  rw [meter_bind,eq] at ok
  exact resolved h tp Q pk _ ok
#print axioms won
end
end Short2755.Primary.RootGame.Alias29.External.Projection
