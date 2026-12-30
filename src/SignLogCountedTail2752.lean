import SignLogCountedProgress2752
import SignLogMarkedRows2752

/-! See SignLogCountedProgress2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist
open Alias29.Contest
open Uniform2752 Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

theorem counted_tail
    (search : ∀ sk m mark D, Covers D → ∀ one, MarkedSearch sk m mark D one)
    (checks : ∀ sk m, CountChecks sk m) :
    ∀ sk m, Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint (KeygenTie.plan.lost sk) (sub.run .sign (sk,m)))] ≤
        (1 : ENNReal) / 2^395 :=
  tail (fun sk m mark => markedRows sk m mark (search sk m mark))
    (fun sk m => (checks sk m).cover)

#print axioms counted_tail
end
end Alias29.U2752.SignerLog.Scan.TargetStages
