import LeafAllReturnedSeed
import TopCall2752

/-! Statement and proofs; built by the lead before landing.

The control area call and the sign-mode leaf subroutine together leave the seed words 16 and 24 unchanged. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem call_seed {h : Hash} {seed : BitVec 128} {s v t : MachineState} {x : Word}
    (l : TopCall.Leaves 0x5808 s v) (a : Returned .sign h seed v t) (hx : x = 16 ∨ x = 24) :
    t.getMem x = s.getMem x :=
  (returned_seed a hx).trans
    (l.frame x (by rcases hx with rfl | rfl <;> decide) (by rcases hx with rfl | rfl <;> decide))

#print axioms call_seed
end Alias29.U2752.LeafAll
