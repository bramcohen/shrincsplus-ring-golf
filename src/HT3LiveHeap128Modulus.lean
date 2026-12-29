import HT3LaunchRefillCompare2752

/-! Statement and proofs; built by the lead before landing.

A state agreeing with the heap off the refilled writes reads the frame 128 modulus word as the join label divisor 1. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Heap128.modulus {t x f : MachineState}
    (heap : Frames.Heap 823 x f)
    (mem : ∀ q, untouched refilledWrites q → t.getMem q = f.getMem q) :
    TopSeek.word t (Frames.addr 128) 12 = Uniform2752.JoinLabel.divisor 1 := by
  have get := live_word mem 128 12 (by decide) (by unfold untouched refilledWrites; decide)
  exact get.trans ((congrArg (BitVec.zeroExtend 64) (heap.readback 128 (by decide) (by decide)).modulus).trans
    (by decide +kernel))

#print axioms Heap128.modulus
end Alias29.U2752.HT3.Launch.Group
