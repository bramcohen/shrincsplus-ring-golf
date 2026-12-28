import KeygenHandoffLeftLabelAfterTwins
import HT3LiveRightExitLabel

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from a right entry with a zero label of the first record, the label of the right
record equals the label of the first record. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
open LeafMark (Mode)

theorem RightEntry.exit_labels_equal {m : Mode} {s u x : MachineState} {a : BitVec 256} {base : Word}
    (e : RightEntry m s u a) (out : TopTwins.Exit u x 0 base)
    (zero : TopSeek.label u 0x4bbb50 = 0) :
    TopSeek.label x 0x4bbcb8 = TopSeek.label x 0x4bbb50 :=
  (e.exit_zero_label out).trans (e.exit_left_zero_label out zero).symm

#print axioms RightEntry.exit_labels_equal
end Alias29.U2752.HT3.Launch
