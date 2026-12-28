import HT3LaunchLazyLoaded2752

/-! Statement and proofs; built by the lead before landing.

At the right tip of frame 521 with the pending read of frame 260, the first partner of the draw of
frame 260 equals the drawn label: both labels are zero. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u f : MachineState} {w : List Word}

theorem right_hit (tip : Tip m h s u f w 521 0x4bc7f8) (pending : Waiting f 260 0x4bc690 0) :
    Draw.equal ⟨260,0,true,0,0x4bc7f8,0x4bc690⟩ f 0 := by
  have e : Draw.partner ⟨260,0,true,0,0x4bc7f8,0x4bc690⟩ 0 = 0x4bc690 := by decide +kernel
  unfold Draw.equal
  rw [e]
  exact tip.record.zero.trans pending.label.symm

#print axioms right_hit
end Alias29.U2752.HT3.Launch.Group.Lazy
