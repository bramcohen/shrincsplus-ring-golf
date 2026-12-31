import SignLogCapLowerReadSite2752
import SignLogCapLowerVisit2752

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
open LowerFrames (count_le addr_nat base seekPC)
open TopSeek (loc Kept full tip)
variable {l : Layer} {s : MachineState} {j n : Nat}

theorem FrameRead.room (f : FrameRead l j n s) (hi : j < count l)
    (ptr : s.getReg .x4 = addr j) (len : n ≤ capacity l j) :
    full s = false ↔ n < capacity l j := by
  rw [full,TopSeek.field,TopSeek.field,ptr,f.finish,f.limit]
  simp only [Bool.not_eq_false',BitVec.ult,decide_eq_true_eq,record_num hi len,heads_num hi]
  omega

theorem FrameRead.leaf (f : FrameRead l j n s) (ptr : s.getReg .x4 = addr j) :
    TopSeek.tip s = true ↔ count l/2 ≤ j := by
  rw [TopSeek.tip,TopSeek.field,ptr,f.left,beq_iff_eq]
  split
  next inner =>
    have := count_le l
    constructor
    · intro eq
      have h := congrArg BitVec.toNat eq
      rw [addr_nat (by omega),LowerFrames.base,show (0 : Word).toNat = 0 from rfl] at h
      omega
    · intro late; omega
  next late => exact iff_of_true rfl (by omega)

theorem FrameRead.visit (f : FrameRead l j n s) (lo : 2 ≤ j) (hi : j < count l)
    (ptr : s.getReg .x4 = addr j) (root : s.getReg .x6 = addr 1)
    (pc : s.pc = seekPC l) (len : n ≤ capacity l j) :
    (n = capacity l j ∧ ∃ t, Steps SignerLog.image s 5 5 t ∧ t.pc = LogHeads.missPC l ∧ Kept s t) ∨
    (n < capacity l j ∧ ∃ t, Steps SignerLog.image s 6 6 t ∧
      t.pc = loc (seekPC l) (if count l/2 ≤ j then 65 else 6) ∧
      t.getReg .x4 = addr j ∧ Kept s t) := by
  have span : TopSeek.Span (s.getReg .x4) 64 := by
    rw [ptr]; exact LowerFrames.frame_span hi
  have ne : s.getReg .x4 ≠ s.getReg .x6 := by
    rw [ptr,root]
    intro e
    have h := congrArg BitVec.toNat e
    rw [addr_nat (hi.trans_le (count_le l)).le,addr_nat (by decide : 1 ≤ 1984),LowerFrames.base,LowerFrames.base] at h
    omega
  rcases Nat.lt_or_eq_of_le len with free|eq
  · obtain ⟨t,run,pos,node,keep⟩ := free_visit pc span ne ((f.room hi ptr len).mpr free)
    simp only [f.leaf ptr] at pos
    exact .inr ⟨free,t,run,pos,node.trans ptr,keep⟩
  · have filled : full s = true := by
      have h := f.room hi ptr len
      cases e : full s
      · exact absurd (h.mp e) (by omega)
      · rfl
    exact .inl ⟨eq,full_exit pc span ne filled⟩

#print axioms FrameRead.visit
end Alias29.U2752.LogHeap.Meter
