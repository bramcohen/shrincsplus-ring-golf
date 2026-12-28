import HT3LiveFourthExitFrame

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the fourth fresh entry, the frame register xor 64 is the address of frame 514. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_exit_sibling_address {m : Mode} {h : Hash} {v u x : MachineState}
    {a : BitVec 256} {base : Word} (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a)
    (out : TopTwins.Exit u x 0 base) : x.getReg .x4 ^^^ 64 = Frames.addr 514 := by
  rw [e.fourth_exit_frame out]
  first | rfl | decide +kernel

#print axioms FreshEntry.fourth_exit_sibling_address
end Alias29.U2752.HT3.Launch
