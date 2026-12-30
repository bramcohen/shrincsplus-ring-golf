import HT3LazyComparedMarks

/-! Statement and proofs; built by the lead before landing.

A comparison of one pending left label with a completed right record preserves everything outside the step word of frame j and the retained bank. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {v z : MachineState} {j : Nat} {l r : Word}

theorem Compared.preserves (c : Compared m v z j l r) (hj : j < 412) (d : Word) :
    Preserves v z [addr j + 24] d :=
  ⟨fun q _ _ out => c.keep q (by simpa using out),c.marks hj⟩

#print axioms Compared.preserves
end Alias29.U2752.HT3.Launch.Group
