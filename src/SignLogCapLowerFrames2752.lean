import SignLogCapLowerReadNum2752
import SignLogCapLowerSaveSite2752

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
variable {l : Layer} {s : MachineState} {j : Nat}

structure FrameRead (l : Layer) (j n : Nat) (s : MachineState) : Prop where
  base : TopSeek.word s (addr j) 0 = lists l j
  finish : TopSeek.word s (addr j) 4 = record l j n
  limit : TopSeek.word s (addr j) 8 = heads l j
  md : TopSeek.word s (addr j) 12 = divisor (modulus l j)
  left : TopSeek.word s (addr j) 16 = if j < count l / 2 then addr (2*j) else 0
  par : TopSeek.word s (addr j) 20 = addr (j/2)
  triple : count l / 2 ≤ j → TopHash.Span (TopSeek.word s (addr j) 40) 72

structure Frames (l : Layer) (a : Account) (s : MachineState) : Prop where
  read : ∀ j, 1 ≤ j → j < count l → FrameRead l j (a.len j) s
  root : a.len 1 = 0

theorem frame_read (hi : j < count l) (f : Fields l j s) : FrameRead l j 0 s := by
  have rd := TopSeek.word_eq_getWord32 (frame_low hi).1.align s
  have fits := narrow (x := lists l j) (by have := (list_span hi.le).2.1; omega)
  have ends := narrow (x := heads l j) (by rw [heads_num hi]; have := past hi; omega)
  constructor
  · exact (rd 0).trans ((congrArg (BitVec.zeroExtend 64) f.start).trans fits)
  · rw [record,show LowerFrames.w (32*0) = 0#64 from rfl,BitVec.add_zero]
    exact (rd 4).trans ((congrArg (BitVec.zeroExtend 64) f.finish).trans fits)
  · exact (rd 8).trans ((congrArg (BitVec.zeroExtend 64) f.limit).trans ends)
  · exact (rd 12).trans ((congrArg (BitVec.zeroExtend 64) f.modulus).trans (narrow (md_small hi)))
  · refine (rd 16).trans ((congrArg (BitVec.zeroExtend 64) f.left).trans ?_)
    split
    next inner => exact left_num inner
    next => rfl
  · exact (rd 20).trans ((congrArg (BitVec.zeroExtend 64) f.parent).trans (parent_num hi))
  · intro tip
    have eq := (rd 40).trans (congrArg (BitVec.zeroExtend 64) (f.triple tip))
    rw [eq,leaf_index tip hi]
    exact triple_span tip hi

theorem frames_empty (read : ∀ j, 1 ≤ j → j < count l → Fields l j s) :
    Frames l Account.empty s := ⟨fun j lo hi => frame_read hi (read j lo hi),rfl⟩

#print axioms frame_read
#print axioms frames_empty
end Alias29.U2752.LogHeap.Meter
