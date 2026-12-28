import HT3LaunchLiveHeap2752

/-! Statement and proofs; built by the lead before landing.

A live heap stays a live heap when one more address is added to its write list. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s t : MachineState} {w : List Word}

theorem LiveHeap.prepend_write (live : LiveHeap s t w) (q : Word) : LiveHeap s t (q :: w) :=
  ⟨live.tree,live.regs,fun x lo hi safe => live.keep x lo hi (fun hx => safe (.tail _ hx))⟩

#print axioms LiveHeap.prepend_write
end Alias29.U2752.HT3.Launch
