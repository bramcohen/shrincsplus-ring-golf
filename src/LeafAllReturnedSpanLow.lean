import LeafAllOutsideSpanLow
import LeafTreeRun

/-! Statement and proofs; built by the lead before landing.

The sign-mode leaf subroutine leaves the span from 0x70010 to 0x710e0 unchanged. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem returned_span_low {h : Hash} {seed : BitVec 128} {v t : MachineState} {q : Word}
    (a : Returned .sign h seed v t) (lo : 0x70010 ≤ q.toNat) (hi : q.toNat < 0x710e0) :
    t.getMem q = v.getMem q :=
  a.frame q (outside_span_low lo hi)

#print axioms returned_span_low
end Alias29.U2752.LeafAll
