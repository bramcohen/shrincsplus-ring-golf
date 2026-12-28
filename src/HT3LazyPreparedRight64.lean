import HT3LaunchReload2752

/-! Statement and proofs; built by the lead before landing.

At the first comparison endpoint the start word of frame 129 is 0x3c5790. -/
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

theorem Prepared.right_start {m : Mode} {h : Hash} {s x z : MachineState} (a : Prepared m h s x z) :
    word z (addr 129) 0 = 0x3c5790 := by
  obtain ⟨o,t,u,v,k,_,_,d⟩ := a.trace
  have st : word x (addr 129) 0 = 0x3c5790 := by
    have g := d.before.group.start
    first | exact g | exact g.trans (by rfl) | exact g.trans (by decide +kernel)
  have hq : addr 129 + alignToDword (BitVec.ofNat 64 0) = addr 129 := by decide +kernel
  rw [← st]
  unfold TopSeek.word
  rw [hq, d.compared.keep (addr 129) (by decide)]

#print axioms Prepared.right_start
end Alias29.U2752.HT3.Launch.Group
