import TopBatchNextStep

namespace Alias29.U2752.TopBatch.Next
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

section
variable {im : Image} {b : Word} {g : Layout} {s t u : MachineState}
variable {i j k : Nat} {xs ys : Items}

theorem Action.extendsList (a : Action g s xs i j ys k) : xs <+: ys := by
  cases a <;> first | exact ⟨[],List.append_nil _⟩ | exact ⟨_,rfl⟩

/-- A trace records each exact cost, cursor and output prefix. -/
inductive Trace (im : Image) (b : Word) (g : Layout) :
    MachineState → Items → Nat → Nat → MachineState → Items → Nat → Prop where
  | more {s u t : MachineState} {xs ys zs : Items} {i j i' j' k n : Nat}
      (atPC : s.pc = TopCombine.loc b 324) (cursor : Cursor g s xs i j)
      (walk : Steps im s k k u) (turn : Turn b g s u xs ys i j k)
      (drop : turns g i' j' + 1 = turns g i j)
      (rest : Trace im b g u ys i' j' t zs n) :
      Trace im b g s xs i j t zs (k+n)
  | request {s t : MachineState} {xs ys : Items} {i j k : Nat}
      (atPC : s.pc = TopCombine.loc b 324) (cursor : Cursor g s xs i j)
      (walk : Steps im s k k t) (turn : Turn b g s t xs ys i j k)
      (pc : t.pc = TopCombine.loc b 240)
      (fresh : ∃ u, Query g s u i j ∧ TopCombine.Skipped u g.r) :
      Trace im b g s xs i j t ys k
  | finish {s u t : MachineState} {xs ys : Items} {i j k : Nat}
      (atPC : s.pc = TopCombine.loc b 324) (cursor : Cursor g s xs i j)
      (walk : Steps im s k k u) (turn : Turn b g s u xs ys i j k)
      (here : u.pc = TopCombine.loc b 351)
      (run : Steps im u (filterCost u g.f ys) (filterCost u g.f ys) t)
      (done : Filtered (TopCombine.loc b 300) u t g.f g.d ys) :
      Trace im b g s xs i j t ys (k + filterCost u g.f ys)

def Exit (b : Word) (g : Layout) (t : MachineState) (ys : Items) : Prop :=
  (t.pc = TopCombine.loc b 240 ∧ Ready g t ys ∧
    ∃ i < g.m, ∃ j < g.n, t.getReg .x17 = w (read t (g.row i)) ∧
      t.getReg .x18 = w (read t (g.col j))) ∨
  (t.pc = (if w (g.f-64) = t.getReg .x6 then TopCombine.loc b 318 else seek (TopCombine.loc b 300)) ∧
   t.getReg .x4 = w (g.f-64) ∧ t.getReg .x7 = (if w (g.f-64) = t.getReg .x6 then 2 else 1) ∧
   read t (g.f+52) = g.d + 4*(survivors ys).length ∧ Output t g.d (survivors ys))

def writes : List Reg := clob ++ [.x4,.x7,.x14,.x15]

theorem finish (c : BatchImage im b) (h : Ready g u ys) (pc : u.pc = TopCombine.loc b 351) :
    ∃ t, Steps im u (filterCost u g.f ys) (filterCost u g.f ys) t ∧
      filterCost u g.f ys ≤ 8*g.cap+10 ∧
      Filtered (TopCombine.loc b 300) u t g.f g.d ys ∧ Exit b g t ys ∧ Frame g u t := by
  have sep := g.frame.2.2
  have kids := g.children.2
  have slots := g.slots.2
  have bound := g.array.2
  have room := h.size
  have count := survivors_length ys
  obtain ⟨t,run,done⟩ := filter_run c.batch (pc.trans (filterPC _).symm)
    h.ctl.ne h.ctl.frame g.frame.1 g.frame.2.1 (by omega)
    h.data.out g.array.1 h.output.listed h.used (by omega)
  have x6 := done.regs .x6 (by decide)
  refine ⟨t,run,?_,done,.inr ⟨?_,done.cursor,?_,done.used,done.data⟩,?_⟩
  · unfold filterCost price endCost
    split <;> omega
  · rw [done.pc,x6,combinePC]
  · rw [done.mode,h.ctl.mode,x6]
  · intro z v ne away
    exact done.words z v ne (by omega)

private theorem issued (x : Cursor g s xs i j) (live : j < g.n)
    (a : Ready g t ys) (frame : Frame g s t) (pc : t.pc = TopCombine.loc b 240)
    (left : t.getReg .x17 = w (read s (g.row i))) (right : t.getReg .x18 = w (read s (g.col j))) :
    Exit b g t ys := by
  have sep := g.frame.2.2
  have kids := g.children.2
  have slots := g.slots.2
  have hi := x.row
  obtain ⟨al,lo,max⟩ := g.left
  obtain ⟨ar,lr,mr⟩ := g.right
  refine .inl ⟨pc,a,i,hi,j,live,?_,?_⟩
  · unfold Layout.row at left ⊢
    rw [frame _ ⟨by omega,by omega⟩ (by omega) (by omega),left]
  · unfold Layout.col at right ⊢
    rw [frame _ ⟨by omega,by omega⟩ (by omega) (by omega),right]

theorem run_le (c : BatchImage im b) (pc : s.pc = TopCombine.loc b 324)
    (h : Cursor g s xs i j) (fuel : Nat) (limit : turns g i j ≤ fuel) :
    ∃ t ys k, Steps im s k k t ∧ k ≤ (7*g.r+16)*fuel + (8*g.cap+10) ∧
      xs <+: ys ∧ ys.length ≤ g.cap ∧ RegsPreserved writes s t ∧ Frame g s t ∧
      Trace im b g s xs i j t ys k ∧ Exit b g t ys := by
  induction fuel generalizing s xs i j with
  | zero =>
    have live := h.col
    unfold turns at limit
    omega
  | succ fuel ih =>
    obtain ⟨u,ys,k,st,bound,a⟩ := step c pc h
    rw [Nat.mul_succ]
    cases a.dest with
    | again here next drop =>
      obtain ⟨t,zs,n,run,budget,pre,size,regs,frame,trace,exit⟩ := ih here next (by omega)
      exact ⟨t,zs,_,st.trans run,by omega,a.effect.extendsList.trans pre,size,
        a.regs.trans regs (by decide) (fun _ e => e),a.frame.trans frame,
        .more pc h st a drop trace,exit⟩
    | matched here live fresh left right =>
      exact ⟨u,ys,k,st,by omega,a.effect.extendsList,a.ready.size,
        fun q hq => a.regs q (fun e => hq ((by decide : ∀ x ∈ clob, x ∈ writes) _ e)),
        a.frame,.request pc h st a here fresh,issued h live a.ready a.frame here left right⟩
    | filter here =>
      obtain ⟨t,run,budget,done,exit,frame⟩ := finish c a.ready here
      exact ⟨t,ys,_,st.trans run,by omega,a.effect.extendsList,a.ready.size,
        a.regs.trans done.regs (by decide) (by decide),a.frame.trans frame,
        .finish pc h st a here run done,exit⟩

theorem run (c : BatchImage im b) (pc : s.pc = TopCombine.loc b 324) (h : Cursor g s xs i j) :
    ∃ t ys k, Steps im s k k t ∧ k ≤ (7*g.r+16)*turns g i j + (8*g.cap+10) ∧
      xs <+: ys ∧ ys.length ≤ g.cap ∧ RegsPreserved writes s t ∧ Frame g s t ∧
      Trace im b g s xs i j t ys k ∧ Exit b g t ys :=
  run_le c pc h _ le_rfl
end

variable {im : Image} {b : Word} {g : Layout} {s t : MachineState}

structure Initial (g : Layout) (s : MachineState) : Prop where
  ptr : s.getReg .x4 = w g.f
  nonroot : s.getReg .x4 ≠ s.getReg .x6
  mode : s.getReg .x7 ≠ 0
  capacity : 0 < g.cap
  left : read s (g.f+16) = g.kids
  start : read (completed s g.f) (g.kids+48) = g.l
  limit : read (completed s g.f) (g.kids+52) = g.row g.m
  data : Data g (completed s g.f)
  empty : read (completed s g.f) (g.f+52) = g.d

theorem load_shared {cb : Bool} (c : TopCombine.Flow im b cb) (h : Initial g s)
    (entry : ∃ u, Steps im s 5 5 u ∧ u.pc = TopCombine.addrAt cb b 318 ∧
      RegsPreserved [.x8] s u ∧ u.mem = (completed s g.f).mem) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = TopCombine.addrAt cb b 322 ∧ Ready g t [] ∧
      RegsPreserved TopCombine.scratch s t ∧ t.mem = (completed s g.f).mem ∧
      t.getReg .x29 = w g.l := by
  obtain ⟨lo,align,sep⟩ := g.frame
  have upper := g.array.2
  have limit := g.slots.2
  have kids := g.children.2
  have hdr : Meta s g.f := ⟨h.ptr,align,by omega⟩
  obtain ⟨u,st,here,reg,mem⟩ := entry
  have ptr := (reg .x4 (by decide)).trans h.ptr
  have child : TopCombine.child u = w g.kids := by
    rw [TopCombine.child,ptr,show w g.f + 16 = w (g.f+16) from bv_ofNat_add _ _,
      word_read,read_congr mem,completed,read_other _ _ (hdr.valid (k := 44) (by decide) (by decide))
        (hdr.valid (k := 16) (by decide) (by decide)) (by omega),h.left]
  have frame : TopCombine.span (u.getReg .x4) 64 := by
    rw [ptr,TopCombine.span,small (by omega),MEMORY_BYTES]; exact ⟨align,by omega⟩
  have both : TopCombine.span (TopCombine.child u) 128 := by
    rw [child,TopCombine.span,small (by omega),MEMORY_BYTES]; exact ⟨g.children.1,by omega⟩
  obtain ⟨v,enter,exit,keep,mode,x28,cur,last⟩ := TopCombine.enter_shared c here frame both
  have same := keep.mem.trans mem
  have regs := reg.trans keep.regs (c := TopCombine.scratch) (by decide) (fun _ e => e)
  rw [child,show w g.kids + 48 = w (g.kids+48) from bv_ofNat_add _ _,
    word_read,read_congr mem,h.start] at cur
  rw [child,show w g.kids + 52 = w (g.kids+52) from bv_ofNat_add _ _,
    word_read,read_congr mem,h.limit] at last
  have ctl : Control g v := ⟨(regs _ (by decide)).trans h.ptr,
    by rw [regs .x4 (by decide),regs .x6 (by decide)]; exact h.nonroot,
    mode,x28.trans child,last⟩
  exact ⟨v,st.trans enter,exit,⟨ctl,h.data.move (fun z _ _ _ => read_congr same z),
    (read_congr same _).trans h.empty,trivial,Nat.zero_le _⟩,regs,same,cur⟩

theorem load (c : BatchImage im b) (pc : s.pc = TopCombine.loc b 300)
    (h : Initial g s) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = TopCombine.loc b 322 ∧ Ready g t [] ∧
      RegsPreserved TopCombine.scratch s t ∧ t.mem = (completed s g.f).mem ∧
      t.getReg .x29 = w g.l := by
  obtain ⟨lo,align,sep⟩ := g.frame
  have upper := g.array.2
  have limit := g.slots.2
  have kids := g.children.2
  have hdr : Meta s g.f := ⟨h.ptr,align,by omega⟩
  obtain ⟨u,st,here,_,reg,mem,_⟩ := finish_list c.batch pc h.mode hdr
  rw [if_neg (by rw [h.left]; omega),combinePC] at here
  exact load_shared c.combine.flow h ⟨u,st,here,reg,mem⟩

theorem full (c : BatchImage im b) (pc : s.pc = TopCombine.loc b 300)
    (h : Initial g s) :
    ∃ t ys k, Steps im s k k t ∧ k ≤ (7*g.r+16)*((g.n+1)*g.m) + (8*g.cap+21) ∧
      ys.length ≤ g.cap ∧ RegsPreserved TopBatch.changed s t ∧
      Frame g (completed s g.f) t ∧ Exit b g t ys ∧
      ((g.m = 0 ∧ ys = [] ∧ k = 10 + filterCost s g.f []) ∨
       ∃ u n, Steps im s 11 11 u ∧ k = 11+n ∧ Trace im b g u [] 0 0 t ys n) := by
  obtain ⟨u,st,here,ready,reg,mem,cur⟩ := load c pc h
  have bound := g.left.2.2
  have test : TopCombine.leftMore u = decide (0 < g.m) := by
    rw [TopCombine.leftMore,cur,ready.ctl.limit,BitVec.ult,Layout.row,small (by omega),small (by omega)]
    exact decide_eq_decide.mpr (by omega)
  by_cases live : 0 < g.m
  · obtain ⟨v,init,next,e,left,right⟩ := TopCombine.begin_right c.combine here
      (by rw [test,decide_eq_true live]) ready.ctl.kidsSpan
    rw [ready.ctl.kids,show w g.kids + 112 = w (g.kids+112) from bv_ofNat_add _ _,
      word_read,ready.data.rightStart] at right
    have start : Cursor g v [] 0 0 :=
      ⟨ready.move (preserve e) e.mem,h.capacity,live,Nat.zero_le _,left.trans cur,right⟩
    obtain ⟨t,ys,n,walk,budget,_,size,kept,frame,trace,exit⟩ := run c next start
    have turns0 : turns g 0 0 = (g.n+1)*g.m := by
      unfold turns
      rw [Nat.sub_zero,Nat.sub_zero,← Nat.mul_succ,show (g.m-1).succ = g.m by omega]
    rw [turns0] at budget
    have both := reg.trans e.regs (c := TopCombine.scratch) (fun _ e => e) (fun _ e => e)
    exact ⟨t,ys,_,(st.trans init).trans walk,by omega,size,both.trans kept (by decide) (by decide),
      (Frame.same (e.mem.trans mem)).trans frame,exit,.inr ⟨v,n,st.trans init,rfl,trace⟩⟩
  · have jump := TopCombine.end_left c.combine here (by rw [test,decide_eq_false live])
    let v := u.setPC (TopCombine.loc b 351)
    have buf : Ready g v [] := ready.move (fun _ _ => rfl) rfl
    obtain ⟨t,run,budget,done,exit,frame⟩ := finish c (u := v) buf rfl
    have regs : RegsPreserved TopCombine.scratch s v := reg
    have eq : filterCost v g.f [] = filterCost s g.f [] := by
      rw [filterCost,regs .x6 (by decide)]; rfl
    exact ⟨t,[],_,(st.trans jump).trans run,by omega,Nat.zero_le _,
      regs.trans done.regs (by decide) (by decide),(Frame.same (show v.mem =
        (completed s g.f).mem from mem)).trans frame,exit,.inl ⟨by omega,rfl,by rw [eq]⟩⟩

end Alias29.U2752.TopBatch.Next
