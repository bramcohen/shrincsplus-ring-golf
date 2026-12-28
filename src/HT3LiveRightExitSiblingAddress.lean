import HT3LiveRightExitFrame

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from a right entry, the frame register with bit 6 flipped is the address of
frame 512. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.exit_sibling_address {m : Mode} {s u x : MachineState} {a : BitVec 256} {base : Word}
    (e : RightEntry m s u a) (out : TopTwins.Exit u x 0 base) :
    x.getReg .x4 ^^^ 64 = Frames.addr 512 := by
  rw [e.exit_frame out]
  rfl

#print axioms RightEntry.exit_sibling_address
end Alias29.U2752.HT3.Launch
