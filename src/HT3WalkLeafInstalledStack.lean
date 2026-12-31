import LeafAllCallStack
import HT3WalkInstalledStack

/-! Statement and proofs; built by the lead before landing.

After the leaf call and the frame installer, the stack pointer is the one the top call started with. -/
namespace Alias29.U2752.HT3
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem leaf_installed_stack {h : Hash} {seed : BitVec 128} {s v L u z : MachineState}
    (leaves : TopCall.Leaves 0x5808 s v) (call : LeafAll.Returned .sign h seed v L)
    (ports : TopCall.Ports 0x5808 L u) (exit : Frames.Exit 0x583c u z) :
    z.getReg .x2 = s.getReg .x2 :=
  (installed_stack ports exit).trans (LeafAll.call_stack leaves call)

#print axioms leaf_installed_stack
end Alias29.U2752.HT3
