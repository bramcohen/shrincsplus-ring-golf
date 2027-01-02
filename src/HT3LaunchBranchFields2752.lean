import HT3LaunchParentFields2752

/-! Recover the fields for descending through frames 128 and 257
from the installed frame table and the first return to seek. -/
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

structure BranchFields (s : MachineState) : Prop where
  room128 : (word s (addr 128) 4).ult (word s (addr 128) 8) = true
  room257 : (word s (addr 257) 4).ult (word s (addr 257) 8) = true
  left128 : word s (addr 128) 16 = addr 256
  left257 : word s (addr 257) 16 = addr 514
  step257 : word s (addr 257) 24 = 0
  cursor257 : word s (addr 257) 28 = 0
  ref : s.getReg .x6 = 0x92040
  mode : s.getReg .x7 = 0

/-- The parent cursor and the two modified frame-256 doublewords
can all change without affecting the descent. -/
theorem BranchFields.move (f : BranchFields s)
    (keep : ∀ q : Word, 0x94000 ≤ q.toNat → q.toNat < 0x96080 →
      q ≠ addr 128 + 24 → q ≠ addr 256 → q ≠ addr 256 + 24 → u.getMem q = s.getMem q)
    (x6 : u.getReg .x6 = s.getReg .x6) (x7 : u.getReg .x7 = s.getReg .x7) :
    BranchFields u := by
  have same (i off : Nat)
      (ok : let q := addr i + alignToDword (BitVec.ofNat 64 off)
            0x94000 ≤ q.toNat ∧ q.toNat < 0x96080 ∧
              q ≠ addr 128 + 24 ∧ q ≠ addr 256 ∧ q ≠ addr 256 + 24) :
      word u (addr i) off = word s (addr i) off := by
    obtain ⟨lo,hi,a,b,c⟩ := ok
    rw [word,word,keep _ lo hi a b c]
  refine ⟨?_,?_,?_,?_,?_,?_,x6.trans f.ref,x7.trans f.mode⟩
  · rw [same _ _ (by decide),same _ _ (by decide)]; exact f.room128
  · rw [same _ _ (by decide),same _ _ (by decide)]; exact f.room257
  · rw [same _ _ (by decide)]; exact f.left128
  · rw [same _ _ (by decide)]; exact f.left257
  · rw [same _ _ (by decide)]; exact f.step257
  · rw [same _ _ (by decide)]; exact f.cursor257

theorem Loaded.branch_fields (a : Loaded m h seed ra sp s) : BranchFields s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,stored,parent⟩ := a.trace
  obtain ⟨_,v,heap,mem⟩ := stored.snapshot.init
  have rd (i off : Nat) (al : (addr i).toNat % 8 = 0)
      (ok : let q := addr i + alignToDword (BitVec.ofNat 64 off)
            0x92040 ≤ q.toNat ∧ q.toNat < 0x9ee00 ∧ q ≠ addr 512 ∧ q ≠ addr 256 + 24) :
      word s (addr i) off = (v.getWord32 (addr i + BitVec.ofNat 64 off)).zeroExtend 64 := by
    obtain ⟨lo,hi,tip,cur⟩ := ok
    rw [← word_eq_getWord32 al,word,word,parent.keep _ tip cur,mem _ lo hi]
  have p := heap.readback 128 (by decide) (by decide)
  have q := heap.readback 257 (by decide) (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_,(parent.retained _ (by decide)).trans stored.snapshot.root,
    parent.mode⟩
  · rw [rd _ _ (by decide) (by decide),rd _ _ (by decide) (by decide)]
    rw (config := { transparency := .default }) [p.finish,p.limit]
    decide +kernel
  · rw [rd _ _ (by decide) (by decide),rd _ _ (by decide) (by decide)]
    rw (config := { transparency := .default }) [q.finish,q.limit]
    decide +kernel
  · exact (rd 128 16 (by decide) (by decide)).trans (congrArg (BitVec.zeroExtend 64) p.left)
  · exact (rd 257 16 (by decide) (by decide)).trans (congrArg (BitVec.zeroExtend 64) q.left)
  · exact (rd 257 24 (by decide) (by decide)).trans (congrArg (BitVec.zeroExtend 64) q.step)
  · exact (rd 257 28 (by decide) (by decide)).trans (congrArg (BitVec.zeroExtend 64) q.cur)

#print axioms BranchFields.move
#print axioms Loaded.branch_fields
end Alias29.U2752.HT3.Launch
