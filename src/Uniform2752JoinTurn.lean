import OwnerLoopStep2752

/-! Refine OwnerLoop.step with the exact successor cursor, saved
input pointers on a miss and the stronger pre-insertion memory frame.
Keep each lookup attached to the branch it actually selects. -/

namespace Alias29.U2752.OwnerLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
open OwnerMatched (Site shift)
open HT3.Loop (Bounds Fields Keep Live ordinary refresh)
open TopBatch (Items w read small)
open TopBatch.Next (Cursor Ready turns clob)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {b : Word} {r : Nat} {s t u : MachineState} {g : HT3.Loop.Layout}
variable {p m n i j k fuel : Nat} {xs ys zs : Items}


inductive Outcome (b : Word) (r : Nat) (g : HT3.Loop.Layout) (p m n : Nat)
    (s t : MachineState) (xs : Items) (i j : Nat) : Items → Prop where
  | last (endRow : j = g.n) (endList : i+1 = g.m)
      (pc : t.pc = loc b (r+127)) (ready : Ready g t xs) (fields : Fields g p m n t) :
      Outcome b r g p m n s t xs i j xs
  | reset (endRow : j = g.n) (more : i+1 < g.m)
      (pc : t.pc = loc b (r+85)) (next : Live g p m n t xs (i+1) 0) :
      Outcome b r g p m n s t xs i j xs
  | skip (lt : j < g.n) (ne : TopCombine.label s .x29 ≠ TopCombine.label s .x31)
      (pc : t.pc = loc b (r+85)) (next : Live g p m n t xs i (j+1)) :
      Outcome b r g p m n s t xs i j xs
  | issue {u : MachineState} (lt : j < g.n) (query : TopBatch.Next.Query g s u i j)
      (none : TopCombine.Skipped u g.r)
      (pc : t.pc = loc b r) (pair : TopHash.PairReady t)
      (state : Live g p m n t xs i (j+1))
      (left : t.getReg .x17 = u.getReg .x17) (right : t.getReg .x18 = u.getReg .x18)
      (mem : t.mem = s.mem) :
      Outcome b r g p m n s t xs i j xs
  | reuse {u : MachineState} {z : Nat} (lt : j < g.n)
      (query : TopBatch.Next.Query g s u i j) (old : z < g.r)
      (hit : TopCombine.agrees u (TopCombine.slot u z))
      (exit : let ys := TopBatch.Next.extend g u xs z
              (t.pc = loc b (r+85) ∧ Live g p m n t ys i (j+1)) ∨
              (t.pc = loc b (r+127) ∧ Ready g t ys ∧ Fields g p m n t ∧ ys.length = g.cap)) :
      Outcome b r g p m n s t xs i j (TopBatch.Next.extend g u xs z)

theorem precise (site : Site b r) (pc : s.pc = loc b (r+85))
    (h : Bounds g p m) (v : Live g p m n s xs i j) :
    ∃ t ys k, Steps Signer.image s (k+guardCost g s j) (k+guardCost g s j) t ∧
      k ≤ 7*g.r+16 ∧ TopBatch.Next.Action g s xs i j ys k ∧
      RegsPreserved clob s t ∧ TopBatch.Next.Frame g s t ∧ Outcome b r g p m n s t xs i j ys := by
  have c := flow site
  have startPC := pc.trans at_compare.symm
  by_cases live : j < g.n
  · obtain ⟨z,cmp,atNext,regs,mem,left,right,here⟩ :=
      TopBatch.Next.compare_one_shared c startPC v.cur live
    by_cases eq : TopCombine.label s .x29 = TopCombine.label s .x31
    · rw [if_neg (by rw [eq]; simp)] at here
      rw [guardCost,if_pos (And.intro live eq)]
      have guard := OwnerBatch.nonroot site (here.trans (shift 93)) atNext.ready.ctl.ne
      let y := z.setPC (loc b (r+108))
      obtain ⟨u,openOld,lookup,st,start,last⟩ := TopCombine.old_start_shared c
        (s := y) (shift 108).symm atNext.ready.ctl.ne atNext.ready.ctl.frameSpan
      change u.getReg .x8 = TopCombine.read z (z.getReg .x4 + 0) at start
      change u.getReg .x9 = TopCombine.read z (z.getReg .x4 + 44) at last
      rw [atNext.ready.ctl.frame,show w g.f + 0 = w g.f from BitVec.add_zero _,
        TopBatch.word_read,atNext.ready.data.start] at start
      rw [atNext.ready.ctl.frame,show w g.f + 44 = w (g.f+44) from bv_ofNat_add _ _,
        TopBatch.word_read,atNext.ready.data.complete] at last
      have query : TopBatch.Next.Query g s u i j :=
        ⟨st.mem.trans mem,eq,st.ptrL.trans left,st.ptrR.trans right,start,last⟩
      have preserved : RegsPreserved [.x8,.x9,.x13] z u := st.kept
      have cur := atNext.advance preserved st.mem
      have slots := g.slots.2
      have bound := g.array.2
      have valid : TopCombine.span (u.getReg .x8) (32*g.r) := by
        rw [start,TopCombine.span,small (by omega),MEMORY_BYTES]
        exact ⟨g.slots.1,by omega⟩
      have lim : (u.getReg .x9).toNat = (u.getReg .x8).toNat + 32*g.r := by
        rw [last,start,small (by omega),small (by omega)]
      obtain ⟨t,k,run,upper,fixed,result⟩ :=
        TopCombine.oldPairs_shared c lookup g.r valid lim cur.writable
      have all := ((cmp.trans guard).trans openOld).trans run
      have kept : RegsPreserved clob s t :=
        (regs.trans preserved (c := clob) (fun _ e => e) (by decide)).trans fixed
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
        exact ⟨t,xs,11+(TopCombine.cost u g.r+1),all.of_eq (by omega) (by omega),by omega,
          .issue live query none,kept,frame,
          .issue live query none (exit.trans at_matched) pair state
            (fixed _ (by decide)) (fixed _ (by decide)) (same.trans query.mem)⟩
      · subst k
        have ready := TopBatch.Next.appended cur start lt fixed save
        have frame : TopBatch.Next.Frame g s t :=
          (TopBatch.Next.Frame.same query.mem).trans (TopBatch.Next.saved_frame cur save)
        refine ⟨t,_,11+(TopCombine.cost u l+5+if TopCombine.moreSpace u then 6 else 7),
          all.of_eq (by omega) (by omega),by omega,.reuse live query lt prev ok,kept,frame,.reuse live query lt ok ?_⟩
        split at exit
        · rename_i avail
          have le : xs.length ≤ (TopBatch.Next.extend g u xs l).length := by simp
          have state : Cursor g t (TopBatch.Next.extend g u xs l) i (j+1) :=
            ⟨ready,by rw [TopBatch.Next.extend_length]; exact cur.remaining.mp avail,cur.row,cur.col,
              (fixed _ (by decide)).trans cur.left,(fixed _ (by decide)).trans cur.right⟩
          exact .inl ⟨exit.trans at_compare,state,v.fields.walk h kept frame,
            v.limit.trans (Nat.add_le_add_left le _)⟩
        · rename_i stop
          have notRoom : ¬ xs.length+1 < g.cap := fun h => stop (cur.remaining.mpr h)
          have size := v.cur.room
          exact .inr ⟨exit.trans at_filter,ready,v.fields.walk h kept frame,
            by rw [TopBatch.Next.extend_length]; omega⟩
    · rw [if_pos (bne_iff_ne.mpr eq)] at here
      simp only [guardCost,eq,and_false,if_false,Nat.add_zero]
      have frame : TopBatch.Next.Frame g s z := .same mem
      exact ⟨z,xs,8,cmp,by omega,.skip live eq,regs,frame,
        .skip live eq (here.trans (shift 85)) ⟨atNext,v.fields.walk h regs frame,v.limit⟩⟩
  · have last := Nat.le_antisymm v.cur.col (Nat.le_of_not_lt live)
    simp only [guardCost,live,false_and,if_false,Nat.add_zero]
    obtain ⟨t,regs,mem,exit⟩ := TopBatch.Next.end_row_shared c startPC v.cur last
    have frame : TopBatch.Next.Frame g s t := .same mem
    have fields := v.fields.walk h regs frame
    rcases exit with ⟨stop,st,next,ready⟩ | ⟨more,st,next,cur⟩
    · exact ⟨t,xs,5,st,by omega,.last last stop,regs,frame,
        .last last stop (next.trans at_filter) ready fields⟩
    · exact ⟨t,xs,6,st,by omega,.reset last more,regs,frame,
        .reset last more (next.trans at_compare) ⟨cur,fields,v.limit⟩⟩

#print axioms precise
end Alias29.U2752.OwnerLoop
