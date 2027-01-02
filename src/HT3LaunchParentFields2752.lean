import HT3Launch2752

/-! Recover the parent link, its STEP and the sibling list address
at the first seek on frame 256 in both images. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek (word word_eq_getWord32)
open LeafMark (Mode)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {s u : MachineState} {h : Hash} {seed : BitVec 128} {ra sp : Word} {m : Mode}

structure ParentFields (s : MachineState) : Prop where
  step : word s (addr 128) 24 = 0
  start : word s (addr 257) 0 = 0x48f7f8
  parent : word s (addr 256) 20 = addr 128

/-- The updated list end and scan cursor of frame 256 do not
overlap the three reads. -/
theorem ParentFields.move (f : ParentFields s)
    (keep : ∀ q : Word, 0x94000 ≤ q.toNat → q.toNat < 0x96080 →
      q ≠ addr 256 → q ≠ addr 256 + 24 → u.getMem q = s.getMem q) : ParentFields u := by
  cases f
  constructor <;> rw [word,keep _ (by decide) (by decide) (by decide) (by decide)] <;>
    assumption

theorem ParentFields.installed (heap : Frames.Heap 823 s u) : ParentFields u := by
  have start : ((Frames.lists 257).truncate 32).zeroExtend 64 = 0x48f7f8 := by decide +kernel
  constructor
  · rw [word_eq_getWord32 (by decide)]
    exact congrArg (BitVec.zeroExtend 64) (heap.readback 128 (by decide) (by decide)).step
  · rw [word_eq_getWord32 (by decide)]
    exact (congrArg (BitVec.zeroExtend 64)
      (heap.readback 257 (by decide) (by decide)).start).trans start
  · rw [word_eq_getWord32 (by decide)]
    exact congrArg (BitVec.zeroExtend 64) (heap.readback 256 (by decide) (by decide)).parent

theorem Loaded.parent_fields (a : Loaded m h seed ra sp s) : ParentFields s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,stored,parent⟩ := a.trace
  obtain ⟨_,_,heap,mem⟩ := stored.snapshot.init
  apply (ParentFields.installed heap).move
  intro q lo hi _ cur
  have tip : q ≠ addr 512 := by rintro rfl; exact absurd hi (by decide)
  exact (parent.keep q tip cur).trans (mem q (by omega) (by omega))

/-- START shares a doubleword with END. A subsequent insertion
preserves START via its lower-half readback, outside the range
covered by ParentFields.move. -/
theorem Loaded.start256 (a : Loaded m h seed ra sp s) :
    word s (addr 256) 0 = 0x48f450 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,stored,parent⟩ := a.trace
  obtain ⟨_,v,heap,mem⟩ := stored.snapshot.init
  have same : word s (addr 256) 0 = word v (addr 256) 0 := by
    rw [word,word,parent.keep _ (by decide) (by decide),mem _ (by decide) (by decide)]
  have start : ((Frames.lists 256).truncate 32).zeroExtend 64 = 0x48f450 := by decide +kernel
  rw [same,word_eq_getWord32 (by decide)]
  exact (congrArg (BitVec.zeroExtend 64)
    (heap.readback 256 (by decide) (by decide)).start).trans start

#print axioms Loaded.start256
#print axioms ParentFields.move
#print axioms ParentFields.installed
#print axioms Loaded.parent_fields
end Alias29.U2752.HT3.Launch
