import HT3LaunchRefilled2752

/-! Statement and proofs; built by the lead before landing.

The refill keeps the start word of frame 129. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem Refilled.right_start {m : Mode} {h : Hash} {s z y : MachineState} {k : Nat}
    (a : Refilled m h s z y k) : word y (addr 129) 0 = word z (addr 129) 0 := by
  obtain ⟨u,v,_,back,_,_,_,_,out⟩ := a.trace
  have hq : addr 129 + alignToDword (BitVec.ofNat 64 0) = addr 129 := by decide +kernel
  unfold TopSeek.word
  rw [hq, out.preserved.keep (addr 129) (by decide +kernel) (by decide +kernel) (by decide),
    back.keep (addr 129) (by decide) (by decide)]

#print axioms Refilled.right_start
end Alias29.U2752.HT3.Launch.Group
