import HT3LiveFourthSiblingStart
import TopSeekRows

/-! Statement and proofs; built by the lead before landing.

After the resume from the fourth fresh entry, the cursor register is 0x4bbe20. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FourthSeek.resume_cursor {m : Mode} {h : Hash} {s v u x y : MachineState} {k : Nat}
    {ans : BitVec 256} {base : Word} (f : FourthSeek m h s v k)
    (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 ans) (out : TopTwins.Exit u x 0 base)
    (sib : x.getReg .x4 ^^^ 64 = Frames.addr 514)
    (cursor : y.getReg .x16 = TopSeek.first x (x.getReg .x4 ^^^ 64)) :
    y.getReg .x16 = 0x4bbe20 := by
  rw [cursor, sib, TopSeek.first_eq]
  exact f.sibling_start e out

#print axioms FourthSeek.resume_cursor
end Alias29.U2752.HT3.Launch
