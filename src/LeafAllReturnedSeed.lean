import LeafAllOutsideSeed
import LeafTreeRun

/-! Statement and proofs; built by the lead before landing.

The sign-mode leaf subroutine leaves the seed words 16 and 24 unchanged. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem returned_seed {h : Hash} {seed : BitVec 128} {v t : MachineState} {x : Word}
    (a : Returned .sign h seed v t) (hx : x = 16 ∨ x = 24) : t.getMem x = v.getMem x :=
  a.frame x (outside_seed hx)

#print axioms returned_seed
end Alias29.U2752.LeafAll
