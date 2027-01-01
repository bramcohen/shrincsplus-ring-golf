import LeafAllReturnedCaller
import TopCallCallerFrame

/-! Statement and proofs; built by the lead before landing.

The control area call and the sign-mode leaf subroutine leave every address below 0x2000, from 0x6210 up to 0x80000, or from 0xff6000 up unchanged. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem call_caller {h : Hash} {seed : BitVec 128} {s v t : MachineState} {q : Word}
    (l : TopCall.Leaves 0x5808 s v) (a : Returned .sign h seed v t)
    (hq : q.toNat < 0x2000 ∨ (0x6210 ≤ q.toNat ∧ q.toNat < 0x80000) ∨ 0xff6000 ≤ q.toNat) :
    t.getMem q = s.getMem q :=
  (returned_caller a hq).trans (l.caller_frame hq)

#print axioms call_caller
end Alias29.U2752.LeafAll
