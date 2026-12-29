import HT3LiveLeftComparedParent128

/-! Statement and proofs; built by the lead before landing.

After the compare of the left partner at frame 128, the parent frame spans 64 bytes. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem LeftCompared.parent_span128 {m : Mode} {u w x f : MachineState} {d r : Word}
    (c : LeftCompared m u w 128 d r) (heap : Frames.Heap 823 x f)
    (mem : ∀ q, untouched refilledWrites q → w.getMem q = f.getMem q) :
    TopHash.Span (TopHash.parent w) 64 := by
  rw [c.parent128 heap mem]
  constructor <;> decide +kernel

#print axioms LeftCompared.parent_span128
end Alias29.U2752.HT3.Launch.Group
