import SignLogChainAgreement2752
import SignLogRetryStages2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.U2752.KeygenPath (queryTrace)
open Alias29.U2752.Signer.Scan.Attached (Layer stage)
open Uniform2752.Digest (Place)
open Issue (Ready treeRun haltRun Prefix TreePath ownerStop)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {h : Hash} {s t v : MachineState} {l : Layer} {i b : ℕ}
    {base chosen : Place} {next : Ready}

theorem tree_miss (path : Prefix image h (stop l) s t i)
    (endAt : Miss s t (stage l) i b) (small : b ≤ CYCLE_LIMIT) :
    Miss s (treeRun h s l).1 (stage l) (treeRun h s l).2.steps b := by
  have pc : t.pc = missPC l := endAt.pc.trans (by cases l <;> rfl)
  have eq := path.finish (Or.inl (Or.inr (Or.inl pc))) (endAt.cost.trans small)
  have state : (treeRun h s l).1 = t := congrArg Prod.fst eq
  have cost : (treeRun h s l).2.steps = i := congrArg Prod.snd eq
  rw [state,cost]
  exact endAt

theorem owner_miss (path : Prefix image h ownerStop s t i)
    (endAt : Miss s t .owner i b) (small : b ≤ CYCLE_LIMIT) :
    Miss s (haltRun h s).1 .owner (haltRun h s).2.steps b := by
  obtain ⟨state,cost⟩ := Issue.owner_result path (Or.inl (Or.inl endAt.pc))
    (endAt.cost.trans small)
  rw [state,cost]
  exact endAt

theorem compare_of_paths {target : ℕ}
    (pass : (evalWithAnswerFn h (run v l target base)).1.pc = successPC l →
      (∀ q ∈ queryTrace h (run v l target chosen), q ∈ queryTrace h (run v l target base)) ∧
      ∃ t i, TreePath h l s t i ∧ i ≤ b ∧
        next (readTarget (evalWithAnswerFn h (run v l target chosen)).1) t ∧ LowerFrame s t)
    (fail : (evalWithAnswerFn h (run v l target base)).1.pc ≠ successPC l →
      ∃ t i, Prefix image h (stop l) s t i ∧ Miss s t (stage l) i b)
    (small : b ≤ CYCLE_LIMIT) : Compare h v s l target base chosen next b := by
  constructor
  · intro hit
    obtain ⟨cover,t,i,path,cost,ok⟩ := pass hit
    obtain ⟨state,steps⟩ := path.result (cost.trans small)
    refine ⟨cover,?_⟩
    rw [state,steps]
    exact ⟨ok,cost⟩
  intro no
  obtain ⟨t,i,path,done⟩ := fail no
  exact tree_miss path done small

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
