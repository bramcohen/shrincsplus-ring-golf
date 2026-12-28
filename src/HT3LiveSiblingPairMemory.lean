import HT3LaunchSibling2752

/-! Statement and proofs; built by the lead before landing.

A sibling pair state for frame 256 keeps every word from 0x94008 up to 0x96018 as it was. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SiblingPair.pair_memory {m : Mode} {x w : MachineState} {l r : Word}
    (b : SiblingPair m x w (Frames.addr 256) l r) (p : Word) (lo : 0x94008 ≤ p.toNat)
    (hi : p.toNat < 0x96018) : w.getMem p = x.getMem p := by
  apply b.keep p
  rintro rfl
  exact absurd hi (by decide)

#print axioms SiblingPair.pair_memory
end Alias29.U2752.HT3.Launch
