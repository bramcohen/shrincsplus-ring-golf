import TopBatchNextRows

/-! Each turn at right_out executes one ordered comparison or one
end-of-row test. A label hit includes the old-pair lookup, with its
exact skip cost and the optional pointer append. -/

namespace Alias29.U2752.TopBatch.Next
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1100000

variable {im : Image} {b : Word} {g : Layout} {s t u : MachineState} {i j k : Nat} {xs ys : Items}

def Frame (g : Layout) (s t : MachineState) :=
  ∀ z, Valid z → z ≠ g.f+52 → (z < g.d ∨ g.d+4*g.cap ≤ z) → read t z = read s z

theorem Frame.same (mem : t.mem = s.mem) : Frame g s t := fun z _ _ _ => read_congr mem z

theorem Frame.trans (a : Frame g s t) (b : Frame g t u) : Frame g s u :=
  fun z v ne d => (b z v ne d).trans (a z v ne d)

theorem saved_frame (h : Cursor g s xs i j)
    (saved : TopCombine.Saved s t (TopCombine.slot s k)) : Frame g s t := by
  intro z v ne d
  have pos := h.valid.2
  have room := h.room
  have bound := v.2
  have sep := g.frame.2.2
  have kids := g.children.2
  have slots := g.slots.2
  have lo : g.d ≤ g.pos xs := Nat.le_add_right _ _
  have keep := saved.keep (w z) (by rw [small (by omega)]; exact v.1)
  rw [h.ready.position,h.ready.ctl.frame,show w g.f + 52 = w (g.f+52) from bv_ofNat_add _ _] at keep
  apply congrArg BitVec.toNat
  apply keep
  · rw [Ne,← BitVec.toNat_inj,small (by omega),small (by omega)]
    unfold Layout.pos; omega
  · rw [Ne,← BitVec.toNat_inj,small (by omega),small (by omega)]
    exact ne

structure Query (g : Layout) (s u : MachineState) (i j : Nat) : Prop where
  mem : u.mem = s.mem
  equal : TopCombine.label s .x29 = TopCombine.label s .x31
  left : u.getReg .x17 = w (read s (g.row i))
  right : u.getReg .x18 = w (read s (g.col j))
  start : u.getReg .x8 = w g.a
  last : u.getReg .x9 = w (g.a+32*g.r)

/-- Cost and effect of a single turn on the output list. -/
inductive Action (g : Layout) (s : MachineState) (xs : Items) (i j : Nat) : Items → Nat → Prop where
  | last (stop : j = g.n) (endList : i+1 = g.m) : Action g s xs i j xs 5
  | reset (stop : j = g.n) (more : i+1 < g.m) : Action g s xs i j xs 6
  | skip (live : j < g.n) (ne : TopCombine.label s .x29 ≠ TopCombine.label s .x31) :
      Action g s xs i j xs 8
  | issue {u : MachineState} (live : j < g.n) (q : Query g s u i j)
      (none : TopCombine.Skipped u g.r) :
      Action g s xs i j xs (11 + (TopCombine.cost u g.r + 1))
  | reuse {u : MachineState} {k : Nat} (live : j < g.n) (q : Query g s u i j)
      (lt : k < g.r) (prev : TopCombine.Skipped u k) (hit : TopCombine.agrees u (TopCombine.slot u k)) :
      Action g s xs i j (extend g u xs k)
        (11 + (TopCombine.cost u k + 5 + if TopCombine.moreSpace u then 6 else 7))

inductive Dest (b : Word) (g : Layout) (s : MachineState) (i j : Nat)
    (t : MachineState) (ys : Items) : Prop where
  | again {i' j' : Nat} (pc : t.pc = TopCombine.loc b 324)
      (next : Cursor g t ys i' j') (drop : turns g i' j' + 1 = turns g i j)
  | matched (pc : t.pc = TopCombine.loc b 240) (live : j < g.n)
      (fresh : ∃ u, Query g s u i j ∧ TopCombine.Skipped u g.r)
      (left : t.getReg .x17 = w (read s (g.row i)))
      (right : t.getReg .x18 = w (read s (g.col j)))
  | filter (pc : t.pc = TopCombine.loc b 351)

structure Turn (b : Word) (g : Layout) (s t : MachineState) (xs ys : Items)
    (i j k : Nat) : Prop where
  effect : Action g s xs i j ys k
  regs : RegsPreserved clob s t
  frame : Frame g s t
  ready : Ready g t ys
  dest : Dest b g s i j t ys

theorem step (c : BatchImage im b) (pc : s.pc = TopCombine.loc b 324)
    (h : Cursor g s xs i j) :
    ∃ t ys k, Steps im s k k t ∧ k ≤ 7*g.r+16 ∧ Turn b g s t xs ys i j k := by
  by_cases live : j < g.n
  · obtain ⟨v,cmp,atNext,regs,mem,left,right,here⟩ := compare_one c pc h live
    by_cases hit : TopCombine.label s .x29 = TopCombine.label s .x31
    · rw [if_neg (by rw [hit]; simp)] at here
      obtain ⟨u,openOld,lookup,st,start,last⟩ := TopCombine.old_start c.combine here
        atNext.ready.ctl.ne atNext.ready.ctl.frameSpan
      rw [atNext.ready.ctl.frame,show w g.f + 0 = w g.f from BitVec.add_zero _,
        word_read,atNext.ready.data.start] at start
      rw [atNext.ready.ctl.frame,show w g.f + 44 = w (g.f+44) from bv_ofNat_add _ _,
        word_read,atNext.ready.data.complete] at last
      have query : Query g s u i j :=
        ⟨st.mem.trans mem,hit,st.ptrL.trans left,st.ptrR.trans right,start,last⟩
      have cur := atNext.advance st.kept st.mem
      have slots := g.slots.2
      have bound := g.array.2
      have valid : TopCombine.span (u.getReg .x8) (32*g.r) := by
        rw [start,TopCombine.span,small (by omega),MEMORY_BYTES]
        exact ⟨g.slots.1,by omega⟩
      have lim : (u.getReg .x9).toNat = (u.getReg .x8).toNat + 32*g.r := by
        rw [last,start,small (by omega),small (by omega)]
      obtain ⟨t,k,run,upper,fixed,result⟩ := TopCombine.oldPairs c.combine lookup g.r valid lim cur.writable
      have all := (cmp.trans openOld).trans run
      have kept : RegsPreserved clob s t :=
        (regs.trans st.kept (c := clob) (fun _ e => e) (by decide)).trans fixed
          (fun _ e => e) (by decide)
      rcases result with ⟨none,count,exit,same⟩ | ⟨l,lt,prev,ok,count,exit,save,_,_⟩
      · subst k
        exact ⟨t,xs,_,all,by omega,.issue live query none,kept,Frame.same (same.trans query.mem),
          (cur.advance fixed same).ready,
          .matched exit live ⟨u,query,none⟩ ((fixed _ (by decide)).trans query.left) ((fixed _ (by decide)).trans query.right)⟩
      · subst k
        have ready := appended cur start lt fixed save
        refine ⟨t,_,_,all,by omega,.reuse live query lt prev ok,kept,
          (Frame.same query.mem).trans (saved_frame cur save),ready,?_⟩
        split at exit
        · rename_i openSlot
          exact .again exit ⟨ready,by rw [extend_length]; exact cur.remaining.mp openSlot,
            cur.row,cur.col,(fixed _ (by decide)).trans cur.left,(fixed _ (by decide)).trans cur.right⟩
            (next_col live)
        · exact .filter exit
    · rw [if_pos (bne_iff_ne.mpr hit)] at here
      exact ⟨v,xs,8,cmp,by omega,.skip live hit,regs,Frame.same mem,atNext.ready,
        .again here atNext (next_col live)⟩
  · have stop : j = g.n := le_antisymm h.col (Nat.le_of_not_lt live)
    obtain ⟨t,regs,mem,result⟩ := end_row c pc h stop
    rcases result with ⟨done,st,here,ready⟩ | ⟨more,st,here,next⟩
    · exact ⟨t,xs,5,st,by omega,.last stop done,regs,Frame.same mem,ready,.filter here⟩
    · exact ⟨t,xs,6,st,by omega,.reset stop more,regs,Frame.same mem,next.ready,
        .again here next (next_row stop more)⟩

end Alias29.U2752.TopBatch.Next
