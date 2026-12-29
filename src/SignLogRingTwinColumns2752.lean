import SignLogRingTwinColumn2752

/-! Extend the common destination prefix by one triple per column.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n : ℕ}

structure Completed (h : Hash) (d j i n : ℕ) (s t u v : MachineState) : Prop where
  left : Charge h s u (i*(1+n)) (i*(70+37*n))
  right : Charge h t v (i*(1+n)) (i*(70+37*n))
  pc : u.pc = if i < width d j then RingRows.pc 91 else RingRows.pc 209
  other : v.pc = if i < width d j then RingRows.pc 91 else RingRows.pc 209
  l : Site d j i n u
  r : Site d j i n v
  frame : Frame s u
  frame' : Frame t v
  eq : Aligned d j u v
  keep : Retain s t u v
  want : u.getReg .x29 = s.getReg .x29
  guard : u.getReg .x31 = s.getReg .x31
  radix : 0 < i → v.getReg .x3 = u.getReg .x3
  data : BufferEq (w (buffer j)) i u v
  hit : ∀ c, c < i → ∀ k, k ≤ n → ∀ a, Hit s (initial c j) k a → Agree u v a

theorem empty_charge (h : Hash) (s : MachineState) : Charge h s s 0 0 :=
  ⟨fun _ ok => .next ok,0,Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Prefix.refl,le_rfl⟩

theorem columns (h : Hash) (l : Site d j 0 n s) (r : Site d j 0 n t)
    (x : s.pc = pc 91) (y : t.pc = pc 91) (eq : Aligned d j s t)
    (hj : j ≤ 45) (hi : i ≤ width d j) : ∃ u v, Completed h d j i n s t u v := by
  induction i with
  | zero =>
    refine ⟨s,t,?_,?_,?_,?_,l,r,fun _ _ => rfl,fun _ _ => rfl,eq,fun _ _ e => e,
      rfl,rfl,fun z => False.elim (by omega),fun c hc => False.elim (by omega),
      fun c hc => False.elim (by omega)⟩
    · simpa only [Nat.zero_mul] using empty_charge h s
    · simpa only [Nat.zero_mul] using empty_charge h t
    · rw [if_pos (width_pos d j),x]
    · rw [if_pos (width_pos d j),y]
  | succ i ih =>
    have lt : i < width d j := hi
    obtain ⟨u,v,prev⟩ := ih lt.le
    obtain ⟨a,b,next⟩ := column h prev.l prev.r (prev.pc.trans (if_pos lt))
      (prev.other.trans (if_pos lt)) prev.eq lt hj
    refine ⟨a,b,?_,?_,next.pc,next.other,next.l,next.r,prev.frame.trans next.frame,
      prev.frame'.trans next.frame',next.eq,prev.keep.trans next.keep,
      next.want.trans prev.want,next.guard.trans prev.guard,fun _ => next.radix,?_,?_⟩
    · rw [Nat.succ_mul,Nat.succ_mul]
      exact prev.left.trans next.left
    · rw [Nat.succ_mul,Nat.succ_mul]
      exact prev.right.trans next.right
    · intro c hc
      by_cases last : c = i
      · subst c
        exact next.write
      · exact prev.data.move next.keep (buffer_ok _) (lt.le.trans (width_max d j)) c (by omega)
    · intro c hc k hk z hit
      by_cases last : c = i
      · subst c
        apply next.hit k hk z
        rw [Hit,prev.want,prev.guard,prev.l.path,← l.path]
        exact hit
      · exact next.keep z (hit.large (path_room l hj)) (prev.hit c (by omega) k hk z hit)

#print axioms empty_charge
#print axioms columns
end Alias29.U2752.Signer.Scan.RingRows.Twin
