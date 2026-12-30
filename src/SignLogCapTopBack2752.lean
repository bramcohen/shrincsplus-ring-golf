import SignLogCapEntry2752
import HT3RootScan2752
import HT3CallerFrameLog
import HT3CallerFrameSeed

/-! See docs/reduction/SignLogCapTopBack2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog (sub)
open SignerLog.Log (LOG)
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem top_zero {entry tree t : MachineState} {mark : Mark}
    (pc : t.pc = 0x1010) (zero : t.getReg .x10 = 0) : TopBack entry tree mark t :=
  ⟨pc,fun nonzero => (nonzero zero).elim⟩

theorem top_accept {x : ShrincsGolf.Input sub.sizes .sign} {s t : MachineState}
    {m n i j : ℕ} (out : HT3.Root.Accepted s t 0x1010 m n i j)
    (read : HT3.Root.Readable s i j) (work : HT3.Root.Workspace (initialState sub .sign x) s)
    (frame : HT3.Launch.CallerFrame (initialState sub .sign x) s) :
    TopBack (initialState sub .sign x) t (HT3.Root.mark s i j) t := by
  have base : dataBase (sub.image .sign) = 0xff6000 := SignerLog.base_eq
  have len : (sub.image .sign).data.length = 40960 := Signer.data_length
  have zero : (initialState sub .sign x).getMem LOG = 0 :=
    ShrincsGolfCandidate.S2795.Machine.Base.initialState_sign_getMem_zero sub x LOG rfl rfl (by decide)
      (by rw [base]; decide) (by rw [base,len]; decide)
  have mem (q : Word) : t.getMem q = s.getMem q := congrFun out.mem q
  exact ⟨out.pc,fun _ => ⟨rfl,out.chosen read work,
    (mem LOG).trans (frame.log.trans zero),fun q hq => (mem q).trans (frame.seed q hq)⟩⟩

#print axioms top_zero
#print axioms top_accept
end Alias29.U2752.LogCap
