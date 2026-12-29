import HT3LaunchRefillCompare2752

/-! Statement and proofs; built by the lead before landing.

After the compare at frame 256, the parent word is the frame 128 address, read back from the heap. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Compared256.parent256 {m : Mode} {h : Hash} {s z y t x f : MachineState} {k : Nat}
    (b : Compared256 m h s z y t k) (heap : Frames.Heap 823 x f)
    (mem : ∀ q, untouched refilledWrites q → t.getMem q = f.getMem q) :
    TopHash.parent t = Frames.addr 128 := by
  have get := live_word mem 256 20 (by decide) (by unfold untouched refilledWrites; decide)
  have e : TopHash.parent t = word t (Frames.addr 256) 20 := by
    rw [TopHash.parent, b.result.frame]
    rfl
  rw [e]
  exact get.trans ((congrArg (BitVec.zeroExtend 64) (heap.readback 256 (by decide) (by decide)).parent).trans
    (by decide +kernel))

#print axioms Compared256.parent256
end Alias29.U2752.HT3.Launch.Group
