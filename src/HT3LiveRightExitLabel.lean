import HT3LiveRightEntryLabel
import TopTwins

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from a right entry, the label word of the first record is still zero. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.exit_zero_label {m : Mode} {s u x : MachineState} {a : BitVec 256} {base : Word}
    (e : RightEntry m s u a) (out : TopTwins.Exit u x 0 base) :
    TopSeek.label x 0x4bbcb8 = 0 := by
  have mem : x.getMem 0x4bbcd0 = u.getMem 0x4bbcd0 := by
    obtain ⟨z,scan,_,rest⟩ := out.scan
    rcases scan with ⟨_,_,same⟩ | ⟨i,hi,_⟩
    · rw [rest 0x4bbcd0 (by rw [e.frame]; decide), same]
    · exact absurd hi (Nat.not_lt_zero _)
  have h := e.zero_label
  change (extractWord32 (u.getMem 0x4bbcd0) 0).zeroExtend 64 = 0 at h
  change (extractWord32 (x.getMem 0x4bbcd0) 0).zeroExtend 64 = 0
  rw [mem]
  exact h

#print axioms RightEntry.exit_zero_label
end Alias29.U2752.HT3.Launch
