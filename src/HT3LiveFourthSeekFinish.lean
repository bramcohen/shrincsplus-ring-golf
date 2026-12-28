import HT3LaunchFourth2752

/-! Statement and proofs; built by the lead before landing.

After the third return and a kept seek step, the end word of frame 514 is 0x4bbe40. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdReturn.seek_finish {m : Mode} {u w y : MachineState} {j : Nat}
    (b : ThirdReturn m u w j) (kept : TopSeek.Kept w y) :
    (extractWord32 (y.getMem (Frames.addr 514)) 1).toNat = 0x4bbe40 := by
  have mem : y.getMem (Frames.addr 514) = w.getMem (Frames.addr 514) := congrFun kept.mem _
  rw [mem]
  exact b.finish

#print axioms ThirdReturn.seek_finish
end Alias29.U2752.HT3.Launch
