import SignLogCapLowerFrames2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count cut addr)
open Uniform2752.JoinLabel (divisor)
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

open LowerFrames (leaf_index)
open LogHeads.Append (pointer)
variable {l : Layer} {s : MachineState} {a : Account} {j n : Nat}

theorem FrameRead.current (f : FrameRead l j n s) (ptr : s.getReg .x4 = addr j) :
    TopHash.start s = lists l j ∧ TopHash.slot s = record l j n ∧
      TopHash.parent s = addr (j/2) := by
  have first := f.base
  have last := f.finish
  rw [TopSeek.word,show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl,BitVec.add_zero] at first
  rw [TopSeek.word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero] at last
  rw [TopHash.start,TopHash.slot,TopHash.parent,ptr]
  exact ⟨first,last,f.par⟩

theorem Frames.site (fs : Frames l a s) (arena : Arena l a s)
    (lo : 2 ≤ j) (hi : j < count l) (free : a.len j < capacity l j)
    (ptr : s.getReg .x4 = addr j) (mode : s.getReg .x7 = 0)
    (ctrl : s.getReg .x3 = 0xb2000) (root : s.getReg .x6 = addr 1) :
    SaveSite l a j (modulus l (j/2)) s := by
  have f := fs.read j (by omega) hi
  have parent := fs.read (j/2) (by omega) (by omega)
  obtain ⟨base,slot,par⟩ := f.current ptr
  have md : TopHash.modulus s = divisor (modulus l (j/2)) := by
    rw [TopHash.modulus,par]
    exact parent.md
  refine ⟨arena,lo,hi,free,free_table hi free ptr base slot par md,base,slot,ptr,mode,
    ctrl,root,par,?_⟩
  intro front
  constructor
  · rw [show j/2 = 1 by omega]; cases l <;> decide
  · rw [ptr]
    exact (TopSeek.word_eq_getWord32 (frame_low hi).1.align s 8).symm.trans f.limit

theorem FrameRead.tip (f : FrameRead l j n s) (ptr : s.getReg .x4 = addr j)
    (hi : j < count l) (leaf : count l/2 ≤ j) (ports : TopHash.Ports s) :
    TopHash.TipReady s := by
  refine ⟨ports,by rw [ptr]; exact (frame_low hi).1,?_⟩
  rw [TopHash.triple,ptr]
  exact f.triple leaf

#print axioms Frames.site
#print axioms FrameRead.tip
end Alias29.U2752.LogHeap.Meter
