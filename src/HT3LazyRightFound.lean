import HT3LazyRightHit

/-! Statement and proofs; built by the lead before landing.

At the right tip of frame 521, the first partner of the draw of frame 260 matches, so the search of
the lazy entry finds it after 25 steps. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u f : MachineState} {w : List Word}

theorem right_found (entry : Entry m f ⟨260,0,true,0,0x4bc7f8,0x4bc690⟩ 16)
    (layout : Layout f ⟨260,0,true,0,0x4bc7f8,0x4bc690⟩)
    (tip : Tip m h s u f w 521 0x4bc7f8) (pending : Group.Waiting f 260 0x4bc690 0) :
    ∃ t, Steps m.image f 25 25 t ∧ Found m f t ⟨260,0,true,0,0x4bc7f8,0x4bc690⟩ 0 :=
  entry.found layout (i := 0) (by decide) (fun r hr => absurd hr (Nat.not_lt_zero r))
    (right_hit tip pending)

#print axioms right_found
end Alias29.U2752.HT3.Launch.Group.Lazy
