import SignLogCapFrame2752
import SignLogResumePath2752
import SignMenuRoute2752

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {s t w u entry tree : MachineState} {h : Hash} {p : Place}
    {n k j b : ℕ} {st : St} {a : BitVec 256} {mark : Mark}

theorem refusal_prefix (r : Refusal.Row) (path : ExitLink image h w t j) (room : j + 54 ≤ b)
    (pc : t.pc = r.stop) (four : t.getReg .x10 = 4)
    (base : t.getReg .x3 = r.control) (link : t.getMem r.control = r.caller)
    (fr : RetryFrame w t) (keep : ∀ q, SavedPath.region q → t.getMem q = w.getMem q) :
    FailurePrefix h w (failedStage r) b := by
  obtain ⟨v,run,miss⟩ := r.refused pc four base link
  have mem (q : Word) : v.getMem q = t.getMem q := congrFun miss.mem q
  have eq : r.failure = failurePC (failedStage r) := by cases r <;> rfl
  exact ⟨v,_,path.trans (ExitLink.steps run),by omega,miss.pc.trans eq,
    ⟨(miss.regs .x2 (by decide)).trans fr.stack,fun q hq => (mem q).trans (fr.mem q hq)⟩,
    fun q hq => (mem q).trans (keep q hq)⟩

theorem HT2Entry.resume_refusal (hit : HT2Entry entry h st s u w n k a p)
    (live : Live' entry h mark (withMemory entry h (SavedPath.projection tree))
      (n+1) (k+1) st s)
    (r : Refusal.Row) (path : ExitLink image h w t j) (room : j + 54 ≤ b)
    (pc : t.pc = r.stop) (four : t.getReg .x10 = 4)
    (base : t.getReg .x3 = r.control) (link : t.getMem r.control = r.caller)
    (fr : RetryFrame w t) (keep : ∀ q, SavedPath.region q → t.getMem q = w.getMem q)
    (hn : 0 < n) (hk : 0 < k) :
    ∃ v y, ExitLink image h w v b ∧
      Live' entry h mark (withMemory entry h (SavedPath.projection tree)) n k y v ∧
      y.1 = (p,failedStage r)::st.1 :=
  hit.resume_path live (refusal_prefix r path room pc four base link fr keep) hn hk

end Alias29.U2752.SignerLog.Scan
