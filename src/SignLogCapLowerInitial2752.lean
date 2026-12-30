import SignLogCapLowerTable2752
import SignLogHeapRead2752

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

variable {l : Layer} {s : MachineState}

theorem initial_table (ptr : s.getReg .x4 = addr (cut l))
    (a : Fields l (cut l) s) (b : Fields l (cut l / 2) s) :
    HT3.Matched.Table s 0 (modulus l (cut l / 2)) ∧
    TopHash.parent s = addr (cut l / 2) := by
  have hi : cut l < count l := by cases l <;> decide
  have lo : 2 ≤ cut l := by cases l <;> decide
  have rd := TopSeek.word_eq_getWord32 (frame_low hi).1.align s
  have rp := TopSeek.word_eq_getWord32
    (frame_low (show cut l / 2 < count l by omega)).1.align s
  have par : TopHash.parent s = addr (cut l / 2) := by
    rw [TopHash.parent,ptr]
    refine (rd 20).trans ((congrArg (BitVec.zeroExtend 64) a.parent).trans ?_)
    cases l <;> rfl
  have narrow : ((lists l (cut l)).truncate 32).zeroExtend 64 = lists l (cut l) := by
    apply BitVec.eq_of_toNat_eq
    have bound := (list_span hi.le).2.1
    rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_setWidth]
    omega
  refine ⟨free_table hi (cap_pos lo hi) ptr ?_ ?_ par ?_,par⟩
  · rw [TopHash.start,ptr]
    have eq := (rd 0).trans ((congrArg (BitVec.zeroExtend 64) a.start).trans narrow)
    rw [TopSeek.word,show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl,BitVec.add_zero] at eq
    exact eq
  · rw [TopHash.slot,ptr,record,show LowerFrames.w (32*0) = 0#64 from rfl,BitVec.add_zero]
    have eq := (rd 4).trans ((congrArg (BitVec.zeroExtend 64) a.finish).trans narrow)
    rw [TopSeek.word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero] at eq
    exact eq
  · rw [TopHash.modulus,par]
    refine (rp 12).trans ((congrArg (BitVec.zeroExtend 64) b.modulus).trans ?_)
    cases l <;> rfl

#print axioms initial_table
end Alias29.U2752.LogHeap.Meter
