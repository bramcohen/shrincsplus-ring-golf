import SignLogCapLowerSpatial2752
import SignLogCapLowerLayout2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count count_le addr addr_nat base)
open Uniform2752.JoinLabel (Fits divisor)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {l : Layer} {s : MachineState} {j n : Nat}

theorem frame_low (hi : j < count l) :
    TopHash.Span (addr j) 64 ∧ (addr j).toNat + 64 ≤ 0xc0000 := by
  have bound := hi.trans_le (count_le l)
  refine ⟨⟨?_,?_,LowerFrames.aligned bound rfl⟩,?_⟩ <;>
    rw [addr_nat bound.le,base] <;> (try unfold MEMORY_BYTES) <;> omega

theorem parent_fit (hi : j < count l) : Fits (modulus l (j/2)) := by
  suffices ∀ d : Nat, 0 < d ∧ (d ≤ 256 ∨ d = 512) → Fits d by
    apply this
    cases l <;> simp only [modulus,schedule,count,LowerFrames.choose] at hi ⊢ <;>
      split_ifs <;> first | decide | omega
  rintro d ⟨pos,small | rfl⟩
  · exact ⟨pos,small.trans (by decide),(Nat.mod_lt _ pos).trans_le small⟩
  · unfold Fits; decide

theorem free_table (hi : j < count l) (lt : n < capacity l j)
    (reg : s.getReg .x4 = addr j) (start : TopHash.start s = lists l j)
    (slot : TopHash.slot s = record l j n) (parent : TopHash.parent s = addr (j/2))
    (md : TopHash.modulus s = divisor (modulus l (j/2))) :
    HT3.Matched.Table s n (modulus l (j/2)) := by
  have node := frame_low hi
  have par := frame_low (show j/2 < count l by omega)
  have ok := room_live hi lt (latest l j n)
  have room := ok.bounds hi
  have low := list_span hi.le
  have dst : TopHash.Span (record l j n) 32 :=
    ⟨(by omega),room.2.trans (by decide),ok.align⟩
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,parent_fit hi,md⟩
  · rw [reg]; exact node.1
  · rw [parent]; exact par.1
  · rw [slot]; exact dst
  · rw [reg,slot]; exact node.2.trans room.1
  · rw [parent,slot]; exact par.2.trans room.1
  · rw [reg,start]; exact node.2.trans low.1
  · rw [start]; exact low.2.2
  · rw [start,slot,record_num hi lt.le]

#print axioms frame_low
#print axioms parent_fit
#print axioms free_table
end Alias29.U2752.LogHeap.Meter
