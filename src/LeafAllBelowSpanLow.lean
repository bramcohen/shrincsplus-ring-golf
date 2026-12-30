import LeafAllCallSpanLow
import HT3FirstEntry2752

/-! Statement and proofs; built by the lead before landing.

After the call, the leaf subroutine and any step that keeps the words below the heap, the span from 0x70010 to 0x710e0 still holds its starting values. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem below_span_low {h : Hash} {seed : BitVec 128} {s v t u : MachineState} {q : Word}
    (l : TopCall.Leaves 0x5808 s v) (a : Returned .sign h seed v t)
    (b : HT3.FirstEntry.BelowHeap t u) (lo : 0x70010 ≤ q.toNat) (hi : q.toNat < 0x710e0) :
    u.getMem q = s.getMem q :=
  (b q (.inr ⟨by omega, by omega⟩)).trans (call_span_low l a lo hi)

#print axioms below_span_low
end Alias29.U2752.LeafAll
