import LeafAllBelowSeed
import HT3CallerFrameSeed

/-! Statement and proofs; built by the lead before landing.

After the call, the leaf return, a step that keeps the words below the heap and any later caller frame the seed words 16 and 24 still hold their starting values. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem frame_seed {h : Hash} {seed : BitVec 128} {s v t u w : MachineState} {x : Word}
    (l : TopCall.Leaves 0x5808 s v) (a : Returned .sign h seed v t)
    (b : HT3.FirstEntry.BelowHeap t u) (frame : HT3.Launch.CallerFrame u w)
    (hx : x = 16 ∨ x = 24) : w.getMem x = s.getMem x :=
  (frame.seed x hx).trans (below_seed l a b hx)

#print axioms frame_seed
end Alias29.U2752.LeafAll
