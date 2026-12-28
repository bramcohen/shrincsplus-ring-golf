import HT3LaunchGroupTip2752

/-! Statement and proofs; built by the lead before landing.

A state holding the frame address, the slot destination and the cursor in the three scan registers, with a
valid slot destination after the frame, is a layout for a twin scan over zero earlier entries. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
set_option autoImplicit false

theorem tip_scan_layout {t : MachineState} {j : Nat} {d : Word} (lo : 1 ≤ j) (hi : j < 824)
    (space : slotOK d) (frame : t.getReg .x4 = addr j) (slot : t.getReg .x8 = d)
    (cursor : t.getReg .x16 = d) : TopTwins.Layout t 0 := by
  obtain ⟨fr,before⟩ := frame_bounds (j := j) lo hi
  have low := fr.lo
  have bound := space.1
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> simp only [cursor,slot,frame]
  exacts [space.2.2,by simp,(slot_span space).hi,fr.align,by omega]

#print axioms tip_scan_layout
end Alias29.U2752.HT3.Launch.Group
