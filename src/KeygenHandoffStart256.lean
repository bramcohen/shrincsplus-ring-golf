import Uniform2752KeygenHandoff
import HT3LaunchParentFields2752

/-! Statement and proofs; built by the lead before landing.

The START word of frame 256 is the installed list address 0x48f450 at every h-free keygen handoff: START shares a doubleword with END, and the first return to seek leaves it unchanged. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
open HT3.Frames (addr)
open TopSeek (word word_eq_getWord32)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem Handoff0.start256 {sk : SecretKey} {w : MachineState} (a : Handoff0 sk w) :
    word w (addr 256) 0 = 0x48f450 := by
  obtain ⟨_,_,_,stored,parent⟩ := a.shape
  obtain ⟨_,v,heap,mem⟩ := stored.snapshot.init
  have same : word w (addr 256) 0 = word v (addr 256) 0 := by
    rw [word,word,parent.keep _ (by decide) (by decide),mem _ (by decide) (by decide)]
  have start : ((HT3.Frames.lists 256).truncate 32).zeroExtend 64 = 0x48f450 := by decide +kernel
  rw [same,word_eq_getWord32 (by decide)]
  exact (congrArg (BitVec.zeroExtend 64)
    (heap.readback 256 (by decide) (by decide)).start).trans start

#print axioms Handoff0.start256
end Alias29.U2752.KeygenPath
