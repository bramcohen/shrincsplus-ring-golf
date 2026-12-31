import KeygenHandoffBranchFields
import HT3LiveLeftComparedNonroot128
import HT3LaunchLiveHeap2752
import HT3LaunchRefillCompare2752

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, after the compare of the left partner at frame 128 on a live heap, the frame register differs from the root register. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
set_option autoImplicit false

theorem Handoff0.left_compared_nonroot128 {sk : SecretKey} {s u w : MachineState} {d r : Word}
    (a : Handoff0 sk s) (c : Group.LeftCompared .keygen u w 128 d r)
    (live : LiveHeap s w Group.refilledWrites) :
    w.getReg .x4 ≠ w.getReg .x6 :=
  c.nonroot128 ((live.regs .x6 (by decide)).trans a.branch_fields.ref)

#print axioms Handoff0.left_compared_nonroot128
end Alias29.U2752.KeygenPath
