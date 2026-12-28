import KeygenHandoffCommon

/-! Statement and proofs; built by the lead before landing.

The two child arrays preserve their START words through the first record and both empty scans at the
h-free keygen handoff: the words at 0x92100 and 0x92140 agree with a single installation. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
open TopBatch (read w)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem Handoff0.starts {sk : SecretKey} {s : MachineState} (a : Handoff0 sk s) :
    ∃ u v, HT3.Frames.Heap 823 u v ∧ read s 0x92100 = read v 0x92100 ∧
      read s 0x92140 = read v 0x92140 := by
  obtain ⟨_,u,v,heap,_,extra⟩ := a.common
  exact ⟨u,v,heap,extra _ (by decide),extra _ (by decide)⟩

#print axioms Handoff0.starts
end Alias29.U2752.KeygenPath
