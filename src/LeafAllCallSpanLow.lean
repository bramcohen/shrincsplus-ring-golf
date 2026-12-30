import LeafAllReturnedSpanLow
import TopCall2752

/-! Statement and proofs; built by the lead before landing.

The control area call and the sign-mode leaf subroutine together leave the span from 0x70010 to 0x710e0 unchanged. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem call_span_low {h : Hash} {seed : BitVec 128} {s v t : MachineState} {q : Word}
    (l : TopCall.Leaves 0x5808 s v) (a : Returned .sign h seed v t)
    (lo : 0x70010 ≤ q.toNat) (hi : q.toNat < 0x710e0) : t.getMem q = s.getMem q :=
  (returned_span_low a lo hi).trans
    (l.frame q (by rintro rfl; exact absurd hi (by decide))
      (by rintro rfl; exact absurd hi (by decide)))

#print axioms call_span_low
end Alias29.U2752.LeafAll
