import HT3LaunchLiveDescent2752
import HT3LaunchMatchedRightUntouched
import HT3LiveFields521Header

/-! Statement and proofs; built by the lead before landing.

After the right-hand writes of the upper history, the installed frame 521 still holds the header word 0x93100. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s u : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem seeking_header_521 (a : Seeking m s u (rightWrites upperWrites 260) 521)
    (r : Loaded m h seed ra sp s) : TopHash.header u = 0x93100 := by
  obtain ⟨_,_,_,_,_,_,heap,mem⟩ := a.live.installed r a.link
  rw [TopHash.header, a.frame, mem _ untouched_right_header_521]
  exact Frames.Fields.header_521 (heap.readback 521 (by decide) (by decide))

#print axioms seeking_header_521
end Alias29.U2752.HT3.Launch.Group
