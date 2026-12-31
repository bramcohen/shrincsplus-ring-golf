import LeafAllBelowSpanLow
import HT3FirstReturn2752

/-! Statement and proofs; built by the lead before landing.

After the call, the leaf return, a step that keeps the words below the heap and the first parent, the packer words from 0x70010 up to 0x710e0 still hold their starting values. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem parent_span_low {h : Hash} {seed : BitVec 128} {s v t u w : MachineState} {q : Word}
    (l : TopCall.Leaves 0x5808 s v) (a : Returned .sign h seed v t)
    (b : HT3.FirstEntry.BelowHeap t u) (parent : HT3.FirstEntry.Parent u w)
    (lo : 0x70010 ≤ q.toNat) (hi : q.toNat < 0x710e0) :
    w.getMem q = s.getMem q :=
  (parent.keep q (by rintro rfl; exact absurd hi (by first | decide | decide +kernel))
    (by rintro rfl; exact absurd hi (by first | decide | decide +kernel))).trans
    (below_span_low l a b lo hi)

#print axioms parent_span_low
end Alias29.U2752.LeafAll
