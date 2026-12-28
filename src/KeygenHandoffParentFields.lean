import Uniform2752KeygenHandoff
import HT3LaunchParentFields2752

/-! Statement and proofs; built by the lead before landing.

The parent link, its STEP and the sibling list address at the first seek on frame 256 hold at every h-free keygen handoff, recovered from the installed frame table and the first return to seek of the shape field. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch
open HT3.Frames (addr)
open TopSeek (word word_eq_getWord32)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem Handoff0.parent_fields {sk : SecretKey} {w : MachineState} (a : Handoff0 sk w) :
    ParentFields w := by
  obtain ⟨_,_,_,stored,parent⟩ := a.shape
  obtain ⟨_,_,heap,mem⟩ := stored.snapshot.init
  apply (ParentFields.installed heap).move
  intro q lo hi _ cur
  have tip : q ≠ addr 512 := by rintro rfl; exact absurd hi (by decide)
  exact (parent.keep q tip cur).trans (mem q (by omega) (by omega))

#print axioms Handoff0.parent_fields
end Alias29.U2752.KeygenPath
