import LeafAllParentPads
import SignEntry2752

/-! Statement and proofs; built by the lead before landing.

From the start of the signer invocation, the packer's padding words after the call, the leaf return, a step that keeps the words below the heap and the first parent still hold the values they had at entry. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem parent_pads_entry {sk : SecretKey} {msg : Message} {h : Hash} {seed : BitVec 128}
    {z s v t u w : MachineState}
    (inv : Signer.Entry.Invocation sk msg z s) (l : TopCall.Leaves 0x5808 s v)
    (a : Returned .sign h seed v t) (b : HT3.FirstEntry.BelowHeap t u)
    (parent : HT3.FirstEntry.Parent u w) :
    Signer.Scan.PathWire.SamePads z w :=
  fun i => (parent_pads l a b parent i).trans (by exact congrFun inv.mem _)

#print axioms parent_pads_entry
end Alias29.U2752.LeafAll
