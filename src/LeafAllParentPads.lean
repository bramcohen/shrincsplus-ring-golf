import LeafAllParentSpanLow
import SignPathPads

/-! Statement and proofs; built by the lead before landing.

After the call, the leaf return, a step that keeps the words below the heap and the first parent, the packer's padding words are unchanged. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem parent_pads {h : Hash} {seed : BitVec 128} {s v t u w : MachineState}
    (l : TopCall.Leaves 0x5808 s v) (a : Returned .sign h seed v t)
    (b : HT3.FirstEntry.BelowHeap t u) (parent : HT3.FirstEntry.Parent u w) :
    Signer.Scan.PathWire.SamePads s w :=
  Signer.Scan.PathWire.same_of_range fun _ lo hi => parent_span_low l a b parent (by omega) hi

#print axioms parent_pads
end Alias29.U2752.LeafAll
