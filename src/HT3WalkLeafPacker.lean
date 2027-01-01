import LeafAllCallCaller
import SignEntry2752

/-! Statement and proofs; built by the lead before landing.

The packer window between the lists and the heap still holds its entry words after the leaf return. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem packer_entry {sk : SecretKey} {msg : Message} {h : Hash} {seed : BitVec 128}
    {z s v L : MachineState} (inv : Signer.Entry.Invocation sk msg z s)
    (l : TopCall.Leaves 0x5808 s v) (a : Returned .sign h seed v L) {q : Word}
    (lo : 0x70000 ≤ q.toNat) (hi : q.toNat < 0x710e0) : L.getMem q = z.getMem q :=
  (call_caller l a (.inr (.inl ⟨by omega, by omega⟩))).trans (by exact congrFun inv.mem q)

#print axioms packer_entry
end Alias29.U2752.LeafAll
