import HT3LiveFourthSiblingStart
import TopSeekRows

/-! Statement and proofs; built by the lead before landing.

After the resume from the fourth fresh entry, the start word at the sibling frame is 0x4bbe20. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FourthSeek.resume_sibling {m : Mode} {h : Hash} {s v u x y : MachineState} {k : Nat}
    {ans : BitVec 256} {base : Word} (f : FourthSeek m h s v k)
    (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 ans) (out : TopTwins.Exit u x 0 base)
    (kept : TopSeek.Kept x y) (slot : y.getReg .x8 = Frames.addr 514) :
    TopSeek.word y (y.getReg .x8) 0 = 0x4bbe20 := by
  have st := f.sibling_start e out
  have km : y.getMem (Frames.addr 514) = x.getMem (Frames.addr 514) := congrFun kept.mem _
  rw [slot, ← TopSeek.first_eq]
  rw [← TopSeek.first_eq] at st
  unfold TopSeek.first at st ⊢
  rw [km]
  exact st

#print axioms FourthSeek.resume_sibling
end Alias29.U2752.HT3.Launch
