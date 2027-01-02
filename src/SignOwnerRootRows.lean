import SignOwnerRootData
import OwnerBatch2752

/-! Concrete row instructions in the owner root. Only an equal-label
pair outside the completed first-pass prefixes reaches the offer. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopCombine (Kept span read Outer Row pointed label leftMore rightMore)
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

variable {s t : MachineState} {h : Tree} {l r k : Nat}

/-- Entering combine initializes both the pass and the left cursor. -/
theorem enter (w : Start h s l r) :
    ∃ t, Steps image s 4 4 t ∧ Kept s t ∧ t.pc = atPC h 322 ∧ Rows t l r := by
  have child : TopCombine.child s = 0x101080 := by rw [TopCombine.child,w.node,w.child]
  obtain ⟨t,e,pc,keep,mode,kids,pos,last⟩ := TopCombine.enter_shared (flow h) w.pc
    (by rw [w.node]; unfold span MEMORY_BYTES; decide)
    (by rw [child]; unfold span MEMORY_BYTES; decide)
  refine ⟨t,e,keep,pc,(keep.regs _ (by decide)).trans w.node,
    (keep.regs _ (by decide)).trans w.root,mode,kids.trans child,?_,cols_copy w.cols (stable keep)⟩
  rw [pos,last,child]
  exact w.rows.move (stable keep)

theorem begin_row (pc : s.pc = atPC h 322) (w : Rows s (l+1) r) :
    ∃ t, Steps image s 2 2 t ∧ Kept s t ∧ t.pc = atPC h 324 ∧ Cursor t l r r := by
  obtain ⟨t,e,go,keep,left,right⟩ := TopCombine.begin_right_shared (flow h) pc
    w.rows.live.1 (by rw [w.kids]; unfold span MEMORY_BYTES; decide)
  have row := w.update keep left
  refine ⟨t,e,keep.toKept,go,row,?_⟩
  rw [right,w.kids,← keep.read]
  exact row.cols

theorem next_row (pc : s.pc = atPC h 324) (w : Cursor s l r 0) :
    ∃ t, Steps image s 4 4 t ∧ Kept s t ∧ t.pc = atPC h 322 ∧ Rows t l r := by
  have last : rightMore s = false := by rw [rightMore,w.kids]; exact w.rest.done
  obtain ⟨t,e,go,keep,left⟩ := TopCombine.end_right_shared (flow h) pc
    (by rw [w.kids]; unfold span MEMORY_BYTES; decide) last
  refine ⟨t,e,keep.toKept,go,(keep.regs _ (by decide)).trans w.node,
    (keep.regs _ (by decide)).trans w.root,keep.mode.trans w.mode,
    keep.kids.trans w.kids,?_,cols_copy w.cols (stable keep.toKept)⟩
  rw [left,keep.limit]
  exact w.rows.tail.move (stable keep.toKept)

theorem exhausted_rows (pc : s.pc = atPC h 322) (w : Rows s 0 r) :
    ∃ t, Steps image s 2 2 t ∧ Kept s t ∧ t.pc = h.pc 55 := by
  have test := TopCombine.end_left_shared (flow h) pc w.rows.done
  have jump := OwnerBatch.root_miss (s := s.setPC (atPC h 351)) (Callback.batch_site h)
    (show atPC h 351 = _ from OwnerLoop.at_filter) (w.node.trans w.root.symm)
  refine ⟨_,test.trans jump,⟨fun x _ => ?_,rfl⟩,?_⟩
  · simp only [MachineState.getReg_setPC]
  · change loc h.seek (90+199) = h.pc 55
    cases h <;> rfl

private theorem cursor_step (w : Cursor s l r (k+1)) (row : Row s t)
    (right : t.getReg .x31 = s.getReg .x31 + 4) : Cursor t l r k := by
  refine ⟨w.toRows.update row.toOuter row.left,?_⟩
  rw [right,limit,row.read]
  exact w.rest.tail.move (stable row.toKept)

private theorem skip_kept (keep : RegsPreserved OwnerBatch.skipClob s t) (mem : t.mem = s.mem) :
    Kept s t := by
  refine ⟨fun x hx => keep x ?_,mem⟩
  cases x <;> first | decide | exact absurd hx (by decide)

private theorem cursor_skip (w : Cursor s l r k)
    (keep : RegsPreserved OwnerBatch.skipClob s t) (mem : t.mem = s.mem) : Cursor t l r k := by
  have m := skip_kept keep mem
  have outer : Outer s t := ⟨m,keep _ (by decide),keep _ (by decide),keep _ (by decide)⟩
  refine ⟨w.toRows.update outer (keep _ (by decide)),?_⟩
  rw [keep .x31 (by decide),limit,m.read]
  exact w.rest.move (stable m)

/-- A right-list comparison always advances x31. Unequal labels need
eight instructions. Equal labels pay at most fifteen more for the
old-pair test, including the jump to the next right slot. -/
theorem compare (pc : s.pc = atPC h 324) (w : Cursor s l r (k+1)) :
    ∃ t d, Steps image s d d t ∧ d ≤ 23 ∧ Kept s t ∧
      (Candidate h t ∨ (t.pc = atPC h 324 ∧ Cursor t l r k)) := by
  have live : rightMore s = true := by rw [rightMore,w.kids]; exact w.rest.live.1
  have zero (x : Word) : x + 0 = x := BitVec.add_zero x
  have left : Entry (pointed s .x29) := by rw [pointed,zero]; exact w.rows.live.2.2
  have right : Entry (pointed s .x31) := by rw [pointed,zero]; exact w.rest.live.2.2
  obtain ⟨u,e,go,row,inc,x,y⟩ := TopCombine.compare_shared (flow h) pc
    (by rw [w.kids]; unfold span MEMORY_BYTES; decide) live
    ⟨w.rows.live.2.1,w.rest.live.2.1,readable left,readable right⟩
  have c := cursor_step w row inc
  by_cases diff : (label s .x29 != label s .x31) = true
  · rw [if_pos diff] at go
    exact ⟨_,8,e,by decide,row.toKept,.inr ⟨go,c⟩⟩
  rw [if_neg diff] at go
  have start : u.pc = loc h.seek (90+93) := go.trans (OwnerMatched.shift 93)
  obtain ⟨t,test,dest,keep,mem⟩ := OwnerBatch.root_pair (Callback.batch_site h) start
    (c.node.trans c.root.symm)
    (by rw [c.root]; unfold TopSeek.Span MEMORY_BYTES; decide)
    (by rw [c.kids]; unfold TopSeek.Span MEMORY_BYTES; decide)
  have cap : OwnerBatch.skipCost u ≤ 15 := by unfold OwnerBatch.skipCost; split_ifs <;> decide
  have last := cursor_skip c keep mem
  refine ⟨_,_,e.trans test,by omega,row.toKept.trans (skip_kept keep mem),?_⟩
  split at dest
  · exact .inr ⟨dest.trans OwnerLoop.at_compare.symm,last⟩
  refine .inl ⟨dest.trans (Callback.batch_offer h),?_,⟨_,_,_,last⟩⟩
  change Entry (t.getReg .x17) ∧ Entry (t.getReg .x18)
  rw [keep .x17 (by decide),keep .x18 (by decide),x,y]
  exact ⟨left,right⟩

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
