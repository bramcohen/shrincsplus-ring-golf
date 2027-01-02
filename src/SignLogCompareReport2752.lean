import SignLogStoppedRefusal2752
import SignLogRetryPrefix2752
import SignLogPathCut2752
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Issue (Prefix)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {h : Hash} {s t : MachineState} {r : Refusal.Row} {i j b : ℕ}

theorem dispatch (path : Prefix image h r.test s t i) (fr : LowerFrame s t)
    (stack : t.getReg .x2 = 0x18d0)
    (suffix : ∃ u, Prefix image h r.test t u j ∧ u.pc = r.failure ∧
      u.getReg .x2 = t.getReg .x2 ∧ ∀ q, u.getMem q = t.getMem q)
    (cost : i+j ≤ b) :
    ∃ u, Prefix image h r.test s u (i+j) ∧ Miss s u (failedStage r) (i+j) b := by
  obtain ⟨u,run,done,base,mem⟩ := suffix
  refine ⟨u,path.trans run,done.trans (by cases r <;> rfl),base.trans stack,?_,cost⟩
  exact ⟨fun q hq => (mem q).trans (fr.route q hq),
    fun x hx => (mem _).trans (fr.log x hx)⟩

theorem dispatch_zero (path : Prefix image h r.test s t i) (fr : LowerFrame s t)
    (stack : t.getReg .x2 = 0x18d0) (pc : t.pc = r.caller) (zero : t.getReg .x10 = 0)
    (cost : i+4 ≤ b) :
    ∃ u, Prefix image h r.test s u (i+4) ∧ Miss s u (failedStage r) (i+4) b :=
  dispatch path fr stack (r.stopped_zero h t pc zero) cost

theorem dispatch_four (path : Prefix image h r.test s t i) (fr : LowerFrame s t)
    (stack : t.getReg .x2 = 0x18d0) (pc : t.pc = r.stop) (four : t.getReg .x10 = 4)
    (base : t.getReg .x3 = r.control) (link : t.getMem r.control = r.caller)
    (cost : i+9 ≤ b) :
    ∃ u, Prefix image h r.test s u (i+9) ∧ Miss s u (failedStage r) (i+9) b :=
  dispatch path fr stack (r.stopped_refusal h pc four base link) cost
end
section
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.Attached (Layer stage)
open Uniform2752.Digest (Place)
open Issue (Prefix)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {h : Hash} {s t w : MachineState} {l : Layer} {p : Place} {i b : ℕ}

theorem report_miss (path : Prefix image h (stop l) w t i)
    (before : LowerFrame w s) (rep : Attached.Route.Report retryExtra p l s t)
    (zero : t.getReg .x10 = 0) (cost : i+4 ≤ b) :
    ∃ u, Prefix image h (stop l) w u (i+4) ∧ Miss w u (stage l) (i+4) b := by
  have pc : t.pc = (lowerRow l).caller := rep.back.trans (by cases l <;> rfl)
  have fr := before.trans (LowerFrame.of_full rep.frame)
  have eq : (lowerRow l).test = stop l := by cases l <;> rfl
  rw [← eq] at path ⊢
  rw [show stage l = failedStage (lowerRow l) by cases l <;> rfl]
  exact dispatch_zero (r := lowerRow l) path fr rep.base pc zero cost
end
section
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
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
