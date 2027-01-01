import SignLogRingTwinTurn2752

/-! Descend the common serial interval and retain any value written
in it on either path. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

def Hit (s : MachineState) (b k : ℕ) (a : Word) : Prop :=
  (w (b+256*k) = s.getReg .x29 ∧ Lane (s.getReg .x30) a) ∨
  (w (b+256*k) = s.getReg .x31 ∧ Lane 8192 a)

structure Matched (h : Hash) (s t u v : MachineState) (b n : ℕ) : Prop where
  left : Charge h s u n (10+37*n)
  right : Charge h t v n (10+37*n)
  pc : u.pc = RingRows.pc 203
  other : v.pc = RingRows.pc 203
  l : Hold s u
  r : Hold t v
  current : Current u v
  keep : Retain s t u v
  written : ∀ k, k ≤ n → ∀ a, Hit s b k a → Agree u v a

variable {s t u v : MachineState} {b k n : ℕ} {a : Word}

theorem Hit.move (hit : Hit s b k a) (hold : Hold s u) : Hit u b k a := by
  rw [Hit,hold.reg .x29 (by decide),hold.reg .x30 (by decide),hold.reg .x31 (by decide)]
  exact hit

theorem Hit.large (hit : Hit s b k a) (room : Room (s.getReg .x30)) : 4192 ≤ a.toNat := by
  rcases hit with ⟨_,p⟩|⟨_,p⟩
  · exact p.large room
  · exact p.large (by unfold Room; decide)

theorem chain (h : Hash) (cur : Current s t) (ps : s.pc = pc 193) (pt : t.pc = pc 193)
    (l : Port s) (r : Port t) (room : Room (s.getReg .x30))
    (fit : b + 256*n < 2^64) (x : s.getReg .x4 = w b) (y : s.getReg .x28 = w (b+256*n)) :
    ∃ u v, Matched h s t u v b n := by
  induction n using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    obtain ⟨u,lu,first⟩ := turn h ps room
    obtain ⟨v,rv,second⟩ := turn h pt (by rw [cur.pointer]; exact room)
    obtain ⟨next,keep,save,guard⟩ := cur.turn_pair room first second
    have written (a : Word) (hit : Hit s b n a) : Agree u v a := by
      rcases hit with ⟨e,p⟩|⟨e,p⟩
      · exact save (y.trans e) a p
      · exact guard (y.trans e) a p
    have dest : u.pc = if 0 < n then pc 168 else pc 203 := by
      rw [first.next,x,y,BitVec.ult,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt fit]
      simp only [decide_eq_true_eq]
      split <;> split <;> first | rfl | omega
    have same : v.pc = u.pc := by rw [second.next,first.next,cur.base,cur.serial]
    cases n with
    | zero =>
      have endpc := dest.trans (if_neg (by decide))
      refine ⟨u,v,lu,rv,endpc,same.trans endpc,first.toHold,second.toHold,next,keep,?_⟩
      intro k hk
      rw [show k = 0 by omega]
      exact written
    | succ n =>
      have step := dest.trans (if_pos (by omega))
      obtain ⟨i,j,call⟩ := links h (first.port l) (second.port r) step (same.trans step)
        next.common next.serial next.value
      have li := first.toHold.trans call.l.toHold
      have rj := second.toHold.trans call.r.toHold
      have front := next.move call.l.toHold call.r.toHold call.value
        (call.r.base.trans (next.base.trans call.l.base.symm)) (call.r.tag.trans call.l.tag.symm)
      have serial : i.getReg .x28 = w (b+256*n) := by
        rw [call.l.tag,first.serial,y]
        change w _ - w 256 = _
        rw [w,w,bv_ofNat_sub (by omega) fit]
        congr 1
      obtain ⟨z,q,out⟩ := ih n (by omega) front call.l.next call.r.next (li.port l) (rj.port r)
        (by rw [li.reg .x30 (by decide)]; exact room) (by omega)
        (call.l.base.trans (first.base.trans x)) serial
      have across : Retain u v i j := fun a ha eq =>
        (call.other a ha).trans (Eq.trans eq (call.frame a ha).symm)
      have tail := across.trans out.keep
      have left := (lu.trans call.left).trans out.left
      have right := (rv.trans call.right).trans out.right
      rw [show 0+1+n = n+1 by omega] at left right
      refine ⟨z,q,left.weaken (by omega),right.weaken (by omega),out.pc,out.other,
        li.trans out.l,rj.trans out.r,out.current,keep.trans tail,?_⟩
      intro k hk a hit
      by_cases last : k = n+1
      · subst k
        exact tail a (hit.large room) (written a hit)
      · exact out.written k (by omega) a (hit.move li)

#print axioms Hit.move
#print axioms Hit.large
#print axioms chain
end Alias29.U2752.Signer.Scan.RingRows.Twin
