import HT3LaunchRefill1282752

/-! Statement and proofs; built by the lead before landing.

After the compare of the left partner at frame 128, the parent word is the frame 64 address, read back from the heap. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem LeftCompared.parent128 {m : Mode} {u w x f : MachineState} {d r : Word}
    (c : LeftCompared m u w 128 d r) (heap : Frames.Heap 823 x f)
    (mem : ∀ q, untouched refilledWrites q → w.getMem q = f.getMem q) :
    TopHash.parent w = Frames.addr 64 := by
  have get := live_word mem 128 20 (by decide) (by unfold untouched refilledWrites; decide)
  have e : TopHash.parent w = word w (Frames.addr 128) 20 := by
    rw [TopHash.parent, c.frame]
    rfl
  rw [e]
  exact get.trans ((congrArg (BitVec.zeroExtend 64) (heap.readback 128 (by decide) (by decide)).parent).trans
    (by decide +kernel))

#print axioms LeftCompared.parent128
end Alias29.U2752.HT3.Launch.Group
