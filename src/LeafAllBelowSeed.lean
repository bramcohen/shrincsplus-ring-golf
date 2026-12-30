import LeafAllCallSeed
import HT3FirstEntry2752

/-! Statement and proofs; built by the lead before landing.

After the call, the leaf subroutine and any step that keeps the words below the heap, the seed words 16 and 24 still hold their starting values. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem below_seed {h : Hash} {seed : BitVec 128} {s v t u : MachineState} {x : Word}
    (l : TopCall.Leaves 0x5808 s v) (a : Returned .sign h seed v t)
    (b : HT3.FirstEntry.BelowHeap t u) (hx : x = 16 ∨ x = 24) :
    u.getMem x = s.getMem x :=
  have low : x.toNat < 0x2000 := by rcases hx with rfl | rfl <;> decide
  (b x (.inl low)).trans (call_seed l a hx)

#print axioms below_seed
end Alias29.U2752.LeafAll
