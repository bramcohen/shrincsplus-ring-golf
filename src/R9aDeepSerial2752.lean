import R9aDeepTurn2752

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

structure Ended (h : Hash) (s t u v : MachineState) (b n : ℕ) : Prop where
  left : Charge h s u n (10+37*n)
  right : Charge h t v n (10+37*n)
  pc : u.pc = RingRows.pc 203
  other : v.pc = RingRows.pc 203
  l : Hold s u
  r : Hold t v
  current : Running u v
  keep : HighKeep s t u v
  bounded : SerialRun s u b n
  bounded' : SerialRun t v b n

variable {s t u v : MachineState} {b d j i n : ℕ}

theorem serialRun (h : Hash) (cur : Running s t) (ps : s.pc = pc 193) (pt : t.pc = pc 193)
    (l : Port s) (r : Port t) (ls : LowSlot s) (rs : LowSlot t)
    (fit : b + 256*n < 2^64) (x : s.getReg .x4 = w b) (y : s.getReg .x28 = w (b+256*n)) :
    ∃ u v, Ended h s t u v b n := by
  induction n using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    obtain ⟨u,lu,first⟩ := turn h ps ls.1
    obtain ⟨v,rv,second⟩ := turn h pt rs.1
    obtain ⟨next,keep⟩ := cur.step ls rs first second
    have dest : u.pc = if 0 < n then pc 168 else pc 203 := by
      rw [first.next,x,y,BitVec.ult,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt fit]
      simp only [decide_eq_true_eq]
      split <;> split <;> first | rfl | omega
    have same : v.pc = u.pc := by rw [second.next,first.next,cur.base,cur.serial]
    cases n with
    | zero =>
      have endpc := dest.trans (if_neg (by decide))
      refine ⟨u,v,lu,rv,endpc,same.trans endpc,first.toHold,second.toHold,next,keep,
        serialZero first y,serialZero second (cur.serial.trans y)⟩
    | succ n =>
      have step := dest.trans (if_pos (by omega))
      obtain ⟨i,j,call,lr,rr⟩ := linkCall h (first.port l) (second.port r) step (same.trans step)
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
        (ls.move li) (rs.move rj) (by omega)
        (call.l.base.trans (first.base.trans x)) serial
      have across : HighKeep u v i j := highKeep fun a ha eq =>
        (call.other a ha).trans (Eq.trans eq (call.frame a ha).symm)
      have tail := across.trans out.keep
      have left := (lu.trans call.left).trans out.left
      have right := (rv.trans call.right).trans out.right
      rw [show 0+1+n = n+1 by omega] at left right
      refine ⟨z,q,left.weaken (by omega),right.weaken (by omega),out.pc,out.other,
        li.trans out.l,rj.trans out.r,out.current,keep.trans tail,
        serialSucc first y li call.frame (fun j => lr j n) out.bounded,
        serialSucc second (cur.serial.trans y) rj call.other (fun j => rr j n) out.bounded'⟩

#print axioms serialRun
end Alias29.U2752.Signer.Scan.RingRows.Twin.Cross
end
