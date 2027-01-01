import HT3Frames2752
import HT3WorkspaceFrame

/-! Statement and proofs; built by the lead before landing.

The frame installer leaves the caller's memory outside the heap untouched. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem installer_caller_frame {u z : MachineState} (e : Frames.Exit 0x583c u z) :
    CallerFrame u z := by
  intro q hq
  refine e.heap.outside q ?_
  unfold Frames.base
  rcases hq with h | ⟨_, h⟩ | h
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr (by omega)

#print axioms installer_caller_frame
end Alias29.U2752.HT3.Launch
