import SignLogReportMiss2752
import SignLogPathCut2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.KeygenPath (queryTrace)
open Alias29.U2752.Signer.Scan
open Attached (Layer revealSteps advanceCost)
open Attached.Route (Request Report Following)
open Uniform2752.Digest (Place)
open Issue (Prefix Ready)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

def After (h : Hash) (old decoded : MachineState) (p : Place) (n k : ℕ) (l : Layer) :
    Ready := fun target u =>
  readTarget u = target ∧ ∃ v,
    Prefix image h (PathWindow.nextStop l) u v (revealSteps l + advanceCost l) ∧
    LowerFrame u v ∧ Following retryExtra old decoded p n k l v ∧ readTarget v = target

variable {h : Hash} {s t w v old decoded : MachineState} {l : Layer}
    {p base chosen : Place} {i b n k target : ℕ}

theorem compare_report (req : Request retryExtra old decoded p n k l s)
    (path : Prefix image h (stop l) w t i) (before : LowerFrame w s)
    (rep : Report retryExtra p l s t)
    (pass : (evalWithAnswerFn h (run v l target base)).1.pc = successPC l →
      t.getReg .x10 = 1 ∧
      (∀ q ∈ queryTrace h (run v l target chosen), q ∈ queryTrace h (run v l target base)) ∧
      (∀ u j, Issue.TreePath h l t u j → j ≤ 684 * Attached.Route.depth p l + 682 →
        readTarget u = readTarget (evalWithAnswerFn h (run v l target chosen)).1))
    (fail : (evalWithAnswerFn h (run v l target base)).1.pc ≠ successPC l →
      t.getReg .x10 = 0)
    (cost : i + (684 * Attached.Route.depth p l + 682) ≤ b) (small : b ≤ CYCLE_LIMIT) :
    Compare h v w l target base chosen (After h old decoded p n k l) b := by
  apply compare_of_paths _ _ small
  · intro hit
    obtain ⟨one,sub,eq⟩ := pass hit
    obtain ⟨u,z,j,pairs,tree,len,out,suffix,hand,next,fr,last⟩ :=
      PathWindow.report_cut h req rep one
    have same := eq u j tree len
    have carry : readTarget z = readTarget u := by
      unfold readTarget
      rw [hand.target,out.target]
    exact ⟨sub,u,i+j,⟨path.trans tree.path,tree.pc⟩,by omega,
      ⟨same,z,suffix,last,next,carry.trans same⟩,before.trans fr⟩
  · intro miss
    obtain ⟨u,run,done⟩ := report_miss path before rep (fail miss) (show i+4 ≤ b by omega)
    exact ⟨u,i+4,run,done⟩

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
