import TopCall2752
import HT3WorkspaceFrame

/-! Statement and proofs; built by the lead before landing.

The packet setup of the control call keeps every caller address. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem ports_caller_frame {L u : MachineState} (p : TopCall.Ports 0x5808 L u) :
    CallerFrame L u := by
  intro q hq
  refine p.frame q ?_ ?_
  · intro e
    subst e
    revert hq
    unfold CallerAddr
    decide
  · intro e
    subst e
    revert hq
    unfold CallerAddr
    decide

#print axioms ports_caller_frame
end Alias29.U2752.HT3.Launch
