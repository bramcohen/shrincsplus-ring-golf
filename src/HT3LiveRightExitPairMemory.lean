import HT3LiveRightExitFrame
import HT3LiveTwinExitKeep

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from a right entry, memory is as it was at every address from 0x94008 up to
0x96018. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.exit_pair_memory {m : Mode} {s u x : MachineState} {a : BitVec 256} {base : Word}
    (e : RightEntry m s u a) (out : TopTwins.Exit u x 0 base) (p : Word)
    (lo : 0x94008 ≤ p.toNat) (hi : p.toNat < 0x96018) : x.getMem p = u.getMem p := by
  apply out.keep_other p
  · rw [e.frame]
    rintro rfl
    exact absurd hi (by decide)
  · rw [e.slot]
    rintro rfl
    exact absurd hi (by decide)
  · intro i hi'
    exact absurd hi' (Nat.not_lt_zero _)

#print axioms RightEntry.exit_pair_memory
end Alias29.U2752.HT3.Launch
