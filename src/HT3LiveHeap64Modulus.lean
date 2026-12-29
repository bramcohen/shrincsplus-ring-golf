import HT3LaunchRefill1282752

/-! Statement and proofs; built by the lead before landing.

A state agreeing with the heap off the refilled writes reads the frame 64 modulus word as the join label divisor. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Heap64.modulus {w x f : MachineState}
    (heap : Frames.Heap 823 x f)
    (mem : ∀ q, untouched refilledWrites q → w.getMem q = f.getMem q) :
    TopSeek.word w (Frames.addr 64) 12 = Uniform2752.JoinLabel.divisor 16 := by
  have get := live_word mem 64 12 (by decide) (by unfold untouched refilledWrites; decide)
  exact get.trans ((congrArg (BitVec.zeroExtend 64) (heap.readback 64 (by decide) (by decide)).modulus).trans
    (by decide +kernel))

#print axioms Heap64.modulus
end Alias29.U2752.HT3.Launch.Group
