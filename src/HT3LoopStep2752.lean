import HT3LoopMeta2752

/-! A comparison advances x31 before looking for a reusable record.
In the new-pair case retain the advanced cursors for the next turn. -/
namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items w small)
open TopBatch.Next (Ready Cursor turns clob)
open TopCombine (loc)
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

variable {im : Image} {b : Word} {s t : MachineState} {g : Layout}
variable {p m n i j : Nat} {xs : Items}

/-- Equality at the actual issue site. See SignLogRetainedBatchTrace2752.md. -/
def SameLabels (t : MachineState) : Prop :=
  TopCombine.read t (t.getReg .x17 + 24) = TopCombine.read t (t.getReg .x18 + 24)

inductive Branch (b : Word) (g : Layout) (p m n : Nat) (xs : Items) (i j : Nat)
    (t : MachineState) : Items → Prop where
  | again {ys : Items} {i' j' : Nat} (here : t.pc = loc b 324)
      (live : Live g p m n t ys i' j') (count : xs.length ≤ ys.length)
      (drop : turns g i' j' + 1 = turns g i j) : Branch b g p m n xs i j t ys
  | done {ys : Items} (here : t.pc = loc b 351) (ready : Ready g t ys)
      (fields : Fields g p m n t) :
      Branch b g p m n xs i j t ys
  | request (here : t.pc = loc b 240) (pair : TopHash.PairReady t)
      (live : Live g p m n t xs i (j+1)) (right : j < g.n) (tags : SameLabels t) :
      Branch b g p m n xs i j t xs

theorem step (c : Matched.Blocks im b) (pc : s.pc = loc b 324)
    (h : Bounds g p m) (v : Live g p m n s xs i j) :
    ∃ t ys k, Steps im s k k t ∧ k ≤ 7*g.r+16 ∧ TopBatch.Next.Action g s xs i j ys k ∧
      RegsPreserved clob s t ∧ Keep g s t ∧ Branch b g p m n xs i j t ys := by
  by_cases hit : j < g.n ∧ TopCombine.label s .x29 = TopCombine.label s .x31
  · obtain ⟨live,eq⟩ := hit
    obtain ⟨z,cmp,atNext,regs,mem,left,right,here⟩ := TopBatch.Next.compare_one c.batch pc v.cur live
    rw [if_neg (by rw [eq]; simp)] at here
    obtain ⟨u,openOld,lookup,st,start,last⟩ := TopCombine.old_start c.batch.combine here
      atNext.ready.ctl.ne atNext.ready.ctl.frameSpan
    rw [atNext.ready.ctl.frame,show w g.f + 0 = w g.f from BitVec.add_zero _,
      TopBatch.word_read,atNext.ready.data.start] at start
    rw [atNext.ready.ctl.frame,show w g.f + 44 = w (g.f+44) from bv_ofNat_add _ _,
      TopBatch.word_read,atNext.ready.data.complete] at last
    have query : TopBatch.Next.Query g s u i j :=
      ⟨st.mem.trans mem,eq,st.ptrL.trans left,st.ptrR.trans right,start,last⟩
    have cur := atNext.advance st.kept st.mem
    have slots := g.slots.2
    have bound := g.array.2
    have valid : TopCombine.span (u.getReg .x8) (32*g.r) := by
      rw [start,TopCombine.span,small (by omega),MEMORY_BYTES]
      exact ⟨g.slots.1,by omega⟩
    have lim : (u.getReg .x9).toNat = (u.getReg .x8).toNat + 32*g.r := by
      rw [last,start,small (by omega),small (by omega)]
    obtain ⟨t,k,run,upper,fixed,result⟩ :=
      TopCombine.oldPairs c.batch.combine lookup g.r valid lim cur.writable
    have all := (cmp.trans openOld).trans run
    have kept : RegsPreserved clob s t :=
      (regs.trans st.kept (c := clob) (fun _ e => e) (by decide)).trans fixed
        (fun _ e => e) (by decide)
    rcases result with ⟨none,count,exit,same⟩ | ⟨l,lt,prev,ok,count,exit,save,_,_⟩
    · subst k
      have frame : TopBatch.Next.Frame g s t := .same (same.trans query.mem)
      have state : Live g p m n t xs i (j+1) :=
        ⟨cur.advance fixed same,v.fields.walk h kept frame,v.limit⟩
      have pair : TopHash.PairReady t :=
        ⟨state.fields.ports,state.cur.ready.ctl.ne,(state.table h).1.space.nodeFrame,
          by rw [fixed .x17 (by decide),query.left]; exact v.fields.left i v.cur.row,
          by rw [fixed .x18 (by decide),query.right]; exact v.fields.right j live⟩
      have tags : SameLabels t := by
        have equal := query.equal
        have atZero (q : Nat) : TopCombine.read s (w q + 0) = w (TopBatch.read s q) :=
          (congrArg (TopCombine.read s) (show w q + 0 = w q from BitVec.add_zero (w q))).trans
            (TopBatch.word_read s q)
        unfold TopCombine.label TopCombine.pointed at equal
        rw [v.cur.left,v.cur.right,atZero (g.row i),atZero (g.col j)] at equal
        have memEq : t.mem = s.mem := same.trans query.mem
        have reread (p : Word) : TopCombine.read t p = TopCombine.read s p := by
          simp only [TopCombine.read,MachineState.getWord32,MachineState.getMem,memEq]
        rw [SameLabels,fixed .x17 (by decide),fixed .x18 (by decide),query.left,query.right]
        simpa only [reread] using equal
      exact ⟨t,xs,_,all,by omega,.issue live query none,kept,ordinary frame,
        .request exit pair state live tags⟩
    · subst k
      have ready := TopBatch.Next.appended cur start lt fixed save
      have frame : TopBatch.Next.Frame g s t :=
        (TopBatch.Next.Frame.same query.mem).trans (TopBatch.Next.saved_frame cur save)
      refine ⟨t,_,_,all,by omega,.reuse live query lt prev ok,kept,ordinary frame,?_⟩
      split at exit
      · rename_i avail
        have le : xs.length ≤ (TopBatch.Next.extend g u xs l).length := by simp
        have state : Cursor g t (TopBatch.Next.extend g u xs l) i (j+1) :=
          ⟨ready,by rw [TopBatch.Next.extend_length]; exact cur.remaining.mp avail,cur.row,cur.col,
            (fixed _ (by decide)).trans cur.left,(fixed _ (by decide)).trans cur.right⟩
        exact .again exit ⟨state,v.fields.walk h kept frame,
          v.limit.trans (Nat.add_le_add_left le _)⟩ le (TopBatch.Next.next_col live)
      · exact .done exit ready (v.fields.walk h kept frame)
  · obtain ⟨t,ys,k,run,cost,turn⟩ := TopBatch.Next.step c.batch pc v.cur
    refine ⟨t,ys,k,run,cost,turn.effect,turn.regs,ordinary turn.frame,?_⟩
    cases turn.dest with
    | filter here => exact .done here turn.ready (v.fields.walk h turn.regs turn.frame)
    | matched _ live fresh _ _ =>
      obtain ⟨_,query,_⟩ := fresh
      exact False.elim (hit ⟨live,query.equal⟩)
    | again here cur drop =>
      have le := turn.effect.extendsList.length_le
      exact .again here ⟨cur,v.fields.walk h turn.regs turn.frame,
        v.limit.trans (Nat.add_le_add_left le _)⟩ le drop

#print axioms step
end Alias29.U2752.HT3.Loop
