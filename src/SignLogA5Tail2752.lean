import SignLogA5Actual2752
import SignLogStageLocations2752
import SignLogTargetTail2752

/-! The capped tail estimate with only the row input left. See SignLogA5Tail2752.md. -/
namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist
open Alias29.Contest
open SignerLog (sub)
open SignerLog.Scan.TargetStages (visit S tailLoaded stage3 stage2 stage1 stage0
  compose ok3 ok2 ok1 carry3 carry2 logLocations)
open Uniform2752.GiveUp.Phys.LogCapTail (CapStageModel HasCappedRows ActiveCappedRows
  Covers hasCappedRows_of_all cap_tail_lt cap_tail_le)
open scoped Classical BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

theorem installedStages (sk : SecretKey) (m : Message) : CapStageModel sub visit S sk m := by
  refine CapStageModel.ofLocations (tailLoaded sk m)
    ⟨stage3 sk m,stage2 sk m,stage1 sk m,stage0 sk m⟩
    ⟨compose sk m,ok3 sk m,ok2 sk m,ok1 sk m,carry3 sk m,carry2 sk m⟩ ?_
  intro D cover
  have loc := logLocations (D := D) sk m (initialState sub .sign (sk,m)) cover
  exact ⟨loc.third,loc.second,loc.first⟩

theorem installedTail
    (rows : ∀ sk m μ, HasCappedRows sub visit S sk m μ) :
    ∀ sk m, Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint (KeygenTie.plan.lost sk) (sub.run .sign (sk,m)))] <
        (58 / 10000 : ENNReal) / 2^395 :=
  cap_tail_lt installedStages rows installedActualCover

theorem installedTailOfActive
    (rows : ∀ sk m μ D, Covers D → ActiveCappedRows sub visit S sk m μ D) :
    ∀ sk m, Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint (KeygenTie.plan.lost sk) (sub.run .sign (sk,m)))] ≤
        (1 : ENNReal) / 2^395 :=
  cap_tail_le installedStages (fun sk m μ => hasCappedRows_of_all (rows sk m μ))
    installedActualCover

#print axioms installedStages
#print axioms installedTail
#print axioms installedTailOfActive
end Alias29.U2752.LogCap.BootProof
