import HT3LaunchFourthTip2752
import HT3LiveFourthParentRead

/-! Statement and proofs; built by the lead before landing.

After a fresh entry of the fourth tip, the parent word of frame 515 is still the frame 257 address. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_stored_parent {m : Mode} {h : Hash} {v u : MachineState}
    {ans : BitVec 256} {buf head : Word}
    (tip : FreshTip m v (Frames.addr 515) (Frames.addr 257) buf head 0x4bbf88)
    (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 ans) :
    TopSeek.word u (Frames.addr 515) 20 = Frames.addr 257 := by
  have q := tip.parent
  unfold TopHash.parent at q
  rw [tip.frame] at q
  unfold TopSeek.word
  have r : u.getMem (Frames.addr 515 + 16#64) = v.getMem (Frames.addr 515 + 16#64) :=
    e.fourth_parent_read
  rw [show alignToDword (BitVec.ofNat 64 20) = 16#64 from rfl,
    show byteOffset (BitVec.ofNat 64 20) / 4 = 1 from rfl, r]
  exact q

#print axioms FreshEntry.fourth_stored_parent
end Alias29.U2752.HT3.Launch
