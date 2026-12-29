import HT3LaunchGroup1292752

/-! Statement and proofs; built by the lead before landing.

The group four run over the slots of frame 129 keeps the joined record at 0x3c3030. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem FourRun.joinedRecord {m : Mode} {h : Hash} {s v x : MachineState} {a : BitVec 256}
    (g : FourRun m h s v x changes516 129 slots129 16)
    (left : JoinedRecord v 0x3c3030 0x48f450 0x48f7f8 a 16) :
    JoinedRecord x 0x3c3030 0x48f450 0x48f7f8 a 16 := by
  refine left.move ?_
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl <;> exact g.preserved.keep _ (by decide) (by decide) (by decide)

#print axioms FourRun.joinedRecord
end Alias29.U2752.HT3.Launch.Group
