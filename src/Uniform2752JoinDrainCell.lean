import Uniform2752JoinDrainBook
import Uniform2752JoinDrainStop

/-! Charge one exactly on a fresh label match. Skipped and unequal pairs leave the counter unchanged. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Recovery
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores.UpperOffer (Entry Pair regs Snapshot)
open LowerFrames (seekPC)
open TopSeek (loc Span)
open LowerSeek (matchedIndex)
open TopCombine (Kept Valid Row Outer leftMore rightMore pointed)
open TopBatch (w read small)
open RingRows (Run)
open JoinSweep (Plan vector normalized rootTest remainingPairs stepAt)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {d s t u : MachineState} {l : Layer} {p : Place} {h : Hash} {a : Plan}
  {x y m i j : Nat} {xs ys : List Nat}

private theorem span_of_entry {x : Word} (e : Entry x) : TopCombine.span x 32 := by
  unfold Entry at e
  unfold TopCombine.span MEMORY_BYTES
  omega

theorem advance_one (g : Grid p l d) (v : Book l a d)
    (r : Inner l d s) (more : rightMore s = true)
    (L : Rows d a (s.getReg .x29) (x::xs)) (R : Cols d a (s.getReg .x31) (y::ys))
    (env : Environment l s) (positive : 0 < slots s) (n : Nat) :
    Finish h p l s ((takes a l d x y).toNat+n) ∨
      ∃ t, Prefix h l s t (takes a l d x y).toNat ∧ Inner l d t ∧
        (t.getReg .x31).toNat = (s.getReg .x31).toNat + 4 ∧ t.getReg .x29 = s.getReg .x29 := by
  have q := r.live more
  obtain ⟨advance,pos⟩ := q.plus g.cols
  have lptr : pointed s .x29 = TopCombine.read d (s.getReg .x29) := by
    rw [pointed,show s.getReg .x29 + 0 = s.getReg .x29 from BitVec.add_zero _,
      r.heap.read_eq (.inr (g.rows.low.trans r.rowPos.1.low))]
  have rptr : pointed s .x31 = TopCombine.read d (s.getReg .x31) := by
    rw [pointed,show s.getReg .x31 + 0 = s.getReg .x31 from BitVec.add_zero _,
      r.heap.read_eq (.inr (g.cols.low.trans q.1.low))]
  have pair := And.intro (g.leftSlot _ r.rowPos) (g.rightSlot _ q)
  have valid : Valid s := ⟨r.rowPos.span g.rows,q.span g.cols,
    by rw [lptr]; exact span_of_entry pair.1,by rw [rptr]; exact span_of_entry pair.2⟩
  obtain ⟨u,e,pc,k,cur,x17,x18⟩ := TopCombine.compare_shared (flow l) r.pc
    (by rw [r.kids]; unfold TopCombine.span; decide) more valid
  have tr := keep_transfer k.toKept
  have col := r.toColumn.keep k.toOuter
  have rows : LiveAt (left d) (leftEnd d) (u.getReg .x29) := by rw [k.left]; exact r.rowPos
  have cols : Pos (right d) (rightEnd d) (u.getReg .x31) := by rw [cur]; exact pos
  have inc := (congrArg BitVec.toNat cur).trans advance
  have lx : read d (s.getReg .x29).toNat = (a.child 2).start+32*x := L.1.2.1
  have ry : read d (s.getReg .x31).toNat = (a.child 3).start+32*y := R.1.2.1
  have lp : pointed s .x29 = w ((a.child 2).start+32*x) := by
    rw [lptr];exact ptr_eq (g.rows.low.trans r.rowPos.1.low) (fun _ _ => rfl) lx
  have rp : pointed s .x31 = w ((a.child 3).start+32*y) := by
    rw [rptr];exact ptr_eq (g.cols.low.trans q.1.low) (fun _ _ => rfl) ry
  have label := v.same (L.2 (by simp)) (R.2 (by simp)) r.toColumn lp rp
    (by rw [lptr];exact pair.1) (by rw [rptr];exact pair.2)
  by_cases diff : TopCombine.label s .x29 != TopCombine.label s .x31
  · rw [if_pos diff] at pc
    have no : rootTest a l (x,y) = false := Bool.eq_false_iff.mpr
      (fun eq => (bne_iff_ne.mp diff) (label.mpr eq))
    have price : takes a l d x y = false := by simp [takes,no]
    rw [price]
    exact .inr ⟨u,Prefix.step e tr env positive,⟨col,pc,rows,cols⟩,inc,k.left⟩
  rw [if_neg diff] at pc
  have yes := label.mp (by simpa using diff)
  have skip := v.skip (x := x) (y := y) col
    (by rw [x17,lp,← lx,JoinAction.word_val]) (by rw [x18,rp,← ry,JoinAction.word_val])
  have paired : Pair (regs u) := by
    change Entry (u.getReg .x17) ∧ Entry (u.getReg .x18)
    rw [x17,x18,lptr,rptr]
    exact pair
  have eqpc : u.pc = loc (seekPC l) (matchedIndex (seekPC l)+93) := by
    rw [pc]; cases l <;> rfl
  obtain ⟨t,jump,w,keep,mem,old|ready⟩ := equal_root eqpc (col.node.trans col.root.symm)
    col.ctrl (by rw [col.root]; unfold Span; decide) (by rw [col.kids]; unfold Span; decide) paired
  · have out : LowerCall.Right l u t := ⟨old.2,(keep _ (by decide)).trans col.ctrl,
      batch_regs keep,w.frame,fun x _ _ => congrFun mem x⟩
    have price : takes a l d x y = false := by simp [takes,skip.mp old.1]
    rw [price]
    exact .inr ⟨t,Prefix.step (e.trans jump) (Batch.chain tr w) env positive,
      resume_inner col rows cols out,by rw [keep .x31 (by decide)];exact inc,
      (keep .x29 (by decide)).trans k.left⟩
  have fresh : Uniform2752.JoinOffers.fresh (stepAt d 1) (x,y) = true := by
    by_contra no'
    have no := Bool.eq_false_iff.mpr no'
    exact Bool.false_ne_true (ready.1.symm.trans (skip.mpr no))
  have price : takes a l d x y = true := by simp [takes,fresh,yes]
  rw [price]
  obtain ⟨pairs,path⟩ := col.heap.trail (g.paths _ _ r.rowPos q) (x17.trans lptr) (x18.trans rptr)
  have stop := ready.2.stop (p := p) (fun _ _ => ⟨pairs,path.test keep mem⟩)
  have before := Prefix.step (h := h) (e.trans jump) (Batch.chain tr w) env positive
  obtain ⟨next,j,used,le,done|⟨again,one,debit⟩⟩ := act h before.env stop
  · exact .inl ⟨t,0,next,j,before,stop,.inl ⟨ready.2.pc,by change 0 < 1+n;omega⟩,
      used,le,done⟩
  subst j
  have out := (again_right (by rw [col.mode];decide) keep mem again).1
  have pos' : 0 < slots next := Nat.pos_of_ne_zero (fun z => again.more (BitVec.eq_of_toNat_eq z))
  have post : Prefix h l t next 1 :=
    ⟨used,kept again.done,again.env before.env,pos',debit⟩
  have cx : next.getReg .x31 = u.getReg .x31 := congrArg Snapshot.r31 out.snapshot
  have cy : next.getReg .x29 = u.getReg .x29 := congrArg Snapshot.r29 out.snapshot
  exact .inr ⟨next,before.chain post,resume_inner col rows cols out,
    by rw [cx];exact inc,cy.trans k.left⟩

#print axioms advance_one

end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Recovery
