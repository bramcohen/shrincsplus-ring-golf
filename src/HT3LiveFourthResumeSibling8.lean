import HT3LiveFourthExitSiblingAddress
import TopSeekRows

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the fourth fresh entry, a register eight that holds the frame register xor 64 holds the address of frame 514. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_exit_sibling_x8 {m : Mode} {h : Hash} {v u x y : MachineState}
    {a : BitVec 256} {base : Word} (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a)
    (out : TopTwins.Exit u x 0 base) (other : y.getReg .x8 = x.getReg .x4 ^^^ 64) :
    y.getReg .x8 = Frames.addr 514 :=
  other.trans (e.fourth_exit_sibling_address out)

#print axioms FreshEntry.fourth_exit_sibling_x8
end Alias29.U2752.HT3.Launch
