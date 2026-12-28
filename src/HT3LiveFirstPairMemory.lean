import HT3LiveSiblingPairMemory

/-! Statement and proofs; built by the lead before landing.

A sibling pair state for frame 256 keeps every word from 0x94008 up to 0x96018 as it was before an earlier
state, when the earlier state did. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SiblingPair.first_pair_memory {m : Mode} {s x w : MachineState} {l r : Word}
    (b : SiblingPair m x w (Frames.addr 256) l r)
    (prev : ∀ p : Word, 0x94008 ≤ p.toNat → p.toNat < 0x96018 → x.getMem p = s.getMem p) :
    ∀ p : Word, 0x94008 ≤ p.toNat → p.toNat < 0x96018 → w.getMem p = s.getMem p := by
  intro p lo hi
  exact (b.pair_memory p lo hi).trans (prev p lo hi)

#print axioms SiblingPair.first_pair_memory
end Alias29.U2752.HT3.Launch
