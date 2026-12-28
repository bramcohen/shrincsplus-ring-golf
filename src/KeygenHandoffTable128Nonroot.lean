import KeygenHandoffBranchFields
import HT3LiveRowNonroot
import HT3LaunchLiveHeap2752

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, the installed frame 128 is not the root frame held in register 6 at a live heap. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
open HT3.Frames (addr)
set_option autoImplicit false
set_option maxRecDepth 16000

theorem Handoff0.table128_nonroot {sk : SecretKey} {s u : MachineState} (a : Handoff0 sk s)
    (live : LiveHeap s u changes128) : addr 128 ≠ u.getReg .x6 :=
  HT3.Launch.Group.live_row_nonroot (j := 128) (by decide) (by decide)
    ((live.regs .x6 (by decide)).trans a.branch_fields.ref)

#print axioms Handoff0.table128_nonroot
end Alias29.U2752.KeygenPath
