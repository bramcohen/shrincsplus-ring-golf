import LowerLeafRanges

/-! Statement and proofs; built by the lead before landing.

The equality of the lower mark buffer of two states can be read in either direction. -/
namespace Alias29.U2752.LowerLeaf.All
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Signer.Scan.Attached (Layer)
set_option autoImplicit false

variable {l : Layer} {s t : MachineState}

theorem Buffer.symm (b : Buffer l s t) : Buffer l t s := by
  intro p lo hi
  exact (b p lo hi).symm

#print axioms Buffer.symm
end Alias29.U2752.LowerLeaf.All
