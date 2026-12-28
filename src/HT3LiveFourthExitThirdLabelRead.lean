import HT3LiveFourthThirdLabelRead
import HT3LiveTwinExitKeep

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the fourth fresh entry, the label word of the third record is as it was. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_exit_third_label_read {m : Mode} {h : Hash} {v u x : MachineState}
    {a : BitVec 256} {base : Word} (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a)
    (out : TopTwins.Exit u x 0 base) : x.getMem 0x4bbe38 = v.getMem 0x4bbe38 := by
  have keep : x.getMem 0x4bbe38 = u.getMem 0x4bbe38 := by
    refine out.keep_other _ ?_ ?_ (fun i hi => absurd hi (Nat.not_lt_zero i))
    · rw [e.frame]; decide
    · rw [e.slot]; decide
  exact keep.trans e.fourth_third_label_read

#print axioms FreshEntry.fourth_exit_third_label_read
end Alias29.U2752.HT3.Launch
