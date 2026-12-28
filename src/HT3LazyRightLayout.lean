import HT3LazyRightEmit

/-! Statement and proofs; built by the lead before landing.

The draw of frame 260 at the right tip of frame 521 has the layout the lazy entry needs: both frames
are in range, the mode and the step word of the parent are as stored, the drawn slot is the start
word of the tip, the base is the start word of the sibling frame 520, and both slots are valid. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u f : MachineState} {w : List Word}

theorem right_layout (tip : Tip m h s u f w 521 0x4bc7f8)
    (pending : Group.Waiting f 260 0x4bc690 0) :
    Layout f ⟨260,0,true,0,0x4bc7f8,0x4bc690⟩ := by
  have slot := pending.slot
  refine ⟨by decide, by decide, tip.toBuilt.mode, ?_, ?_, ?_, tip.toBuilt.slot, slot.1, slot.2.2, ?_,
    by decide⟩
  · simpa [Draw.step] using pending.step
  · simpa [Draw.child] using tip.toBuilt.start
  · simpa [Draw.sibling] using pending.start
  · simpa [Draw.length] using slot.2.1

#print axioms right_layout
end Alias29.U2752.HT3.Launch.Group.Lazy
