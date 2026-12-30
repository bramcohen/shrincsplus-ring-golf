import HT3ParentLink
import LeafAllReturnedSaved

/-! Statement and proofs; built by the lead before landing.

After the control area call, the leaf return, the record store and the first parent, the link word at 0xb2000 is the caller's return address. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem parent_link {h : Hash} {seed : BitVec 128} {s v t u w : MachineState} {a : BitVec 256}
    (call : TopCall.Leaves 0x5808 s v) (leaves : Returned .sign h seed v t)
    (store : HT3.FirstEntry.Stored t u a) (parent : HT3.FirstEntry.Parent u w) :
    w.getMem 0xb2000 = s.getReg .x1 :=
  (HT3.FirstEntry.Parent.link_start store parent).trans (returned_saved call leaves)

#print axioms parent_link
end Alias29.U2752.LeafAll
