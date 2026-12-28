import KeygenHandoffInitial
import HT3LaunchLiveHeap2752

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, every live heap that does not write the saved-link word keeps the control
state of the initial entry: the stable registers and the saved link are unchanged. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
set_option autoImplicit false
set_option maxRecDepth 16000

theorem Handoff0.live_control {sk : SecretKey} {s u : MachineState} {writes : List Word}
    (a : Handoff0 sk s) (live : LiveHeap s u writes) (link : (0xb2000 : Word) ∉ writes) :
    HT3.Before.Control u 0x1020 :=
  a.initial.1.control.move (fun i hi => live.regs i (.tail _ hi))
    (live.keep 0xb2000 (by decide) (by decide) link)

#print axioms Handoff0.live_control
end Alias29.U2752.KeygenPath
