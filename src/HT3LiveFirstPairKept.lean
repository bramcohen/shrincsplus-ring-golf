import HT3LiveFirstPairMemory
import HT3LaunchPartner2752

/-! Statement and proofs; built by the lead before landing.

A sibling pair state for frame 256 keeps the persistent registers and the table interval as they were before an
earlier state, when the earlier states did. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SiblingPair.first_pair_kept {m : Mode} {s x w : MachineState} {l r : Word}
    (b : SiblingPair m x w (Frames.addr 256) l r)
    (regs : ∀ i ∈ FirstEntry.persistent, w.getReg i = s.getReg i)
    (prev : ∀ p : Word, 0x94008 ≤ p.toNat → p.toNat < 0x96018 → x.getMem p = s.getMem p) :
    PairKept s w :=
  ⟨regs,b.first_pair_memory prev⟩

#print axioms SiblingPair.first_pair_kept
end Alias29.U2752.HT3.Launch
