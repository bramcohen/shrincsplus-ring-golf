import HT3LazyRightLayout

/-! Statement and proofs; built by the lead before landing.

The first matching right-tip draw at frame 260 emits without a separate layout hypothesis: the layout
of the draw comes from the tip at frame 521 and the pending reads of frame 260. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u f : MachineState} {w : List Word} {seed : BitVec 128}
  {ra sp : Word}

theorem right_return (entry : Entry m f ⟨260,0,true,0,0x4bc7f8,0x4bc690⟩ 16)
    (tip : Tip m h s u f w 521 0x4bc7f8) (pending : Group.Waiting f 260 0x4bc690 0)
    (root : Loaded m h seed ra sp s)
    (output : Output f ([addr 521] ++ w) 260 0 1) :
    ∃ t v z, Steps m.image f 25 25 t ∧
      Returned m h s f t v z ⟨260,0,true,0,0x4bc7f8,0x4bc690⟩ ([addr 521] ++ w) 0 1 0 :=
  right_emit entry (right_layout tip pending) tip pending root output

#print axioms right_return
end Alias29.U2752.HT3.Launch.Group.Lazy
