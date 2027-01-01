import R9aDeepColumn2752

/-! See R9aDeep2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.RingRows.Twin.Cross
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n : ℕ}
structure Filled (h : Hash) (d j i n : ℕ) (s t u v : MachineState) : Prop where
  left : Charge h s u (i*(1+n)) (i*(70+37*n))
  right : Charge h t v (i*(1+n)) (i*(70+37*n))
  pc : u.pc = if i < width d j then RingRows.pc 91 else RingRows.pc 209
  other : v.pc = if i < width d j then RingRows.pc 91 else RingRows.pc 209
  l : Site d j i n u
  r : Site d j i n v
  frame : Frame s u
  frame' : Frame t v
  eq : AlignedAt d j u v
  keep : HighKeep s t u v
  radix : 0 < i → v.getReg .x3 = u.getReg .x3
  data : BufferEq (w (buffer j)) i u v
  want : u.getReg .x29 = s.getReg .x29
  guard : u.getReg .x31 = s.getReg .x31
  want' : v.getReg .x29 = t.getReg .x29
  guard' : v.getReg .x31 = t.getReg .x31
  empty : i = 0 → u = s
  empty' : i = 0 → v = t
  bounded : ColumnInput d j s → ColumnsBound s u i j n
  bounded' : ColumnInput d j t → ColumnsBound t v i j n

theorem fillColumns (h : Hash) (l : Site d j 0 n s) (r : Site d j 0 n t)
    (x : s.pc = pc 91) (y : t.pc = pc 91) (eq : AlignedAt d j s t)
    (hj : j ≤ 45) (hi : i ≤ width d j) : ∃ u v, Filled h d j i n s t u v := by
  induction i with
  | zero =>
    refine ⟨s,t,?_,?_,?_,?_,l,r,fun _ _ => rfl,fun _ _ => rfl,eq,fun _ _ e => e,
      fun z => False.elim (by omega),
      fun c hc => False.elim (by omega),rfl,rfl,rfl,rfl,
      (fun _ => rfl),(fun _ => rfl),(fun _ => columnsZero s j n),(fun _ => columnsZero t j n)⟩
    · simpa only [Nat.zero_mul] using empty_charge h s
    · simpa only [Nat.zero_mul] using empty_charge h t
    · rw [if_pos (width_pos d j),x]
    · rw [if_pos (width_pos d j),y]
  | succ i ih =>
    have lt : i < width d j := hi
    obtain ⟨u,v,prev⟩ := ih lt.le
    obtain ⟨a,b,next⟩ := oneColumn h prev.l prev.r (prev.pc.trans (if_pos lt))
      (prev.other.trans (if_pos lt)) prev.eq lt hj
    refine ⟨a,b,?_,?_,next.pc,next.other,next.l,next.r,prev.frame.trans next.frame,
      prev.frame'.trans next.frame',next.eq,prev.keep.trans next.keep,
      fun _ => next.radix,?_,next.want.trans prev.want,next.guard.trans prev.guard,
      next.want'.trans prev.want',next.guard'.trans prev.guard',
      fun h => False.elim (by omega),fun h => False.elim (by omega),?_,?_⟩
    · rw [Nat.succ_mul,Nat.succ_mul]
      exact prev.left.trans next.left
    · rw [Nat.succ_mul,Nat.succ_mul]
      exact prev.right.trans next.right
    · intro c hc
      by_cases last : c = i
      · subst c
        exact next.write
      · exact next.keep.bufferEq prev.data (lt.le.trans (width_max d j)) c (by omega)

    · intro cond
      have old := prev.bounded cond
      have input : ColumnInput d j u := by
        refine ⟨?_,by rw [prev.guard]; exact cond.seed,by rw [prev.want]; exact cond.skip⟩
        intro zero
        by_cases pos : 0 < i
        · exact old.radix pos
        · have same := prev.empty (by omega)
          rw [same] at zero ⊢
          exact cond.pair zero
      exact columnsSucc hj old prev.want prev.guard (next.bounded input)
    · intro cond
      have old := prev.bounded' cond
      have input : ColumnInput d j v := by
        refine ⟨?_,by rw [prev.guard']; exact cond.seed,by rw [prev.want']; exact cond.skip⟩
        intro zero
        by_cases pos : 0 < i
        · exact old.radix pos
        · have same := prev.empty' (by omega)
          rw [same] at zero ⊢
          exact cond.pair zero
      exact columnsSucc hj old prev.want' prev.guard' (next.bounded' input)

#print axioms fillColumns
end Alias29.U2752.Signer.Scan.RingRows.Twin.Cross
end
