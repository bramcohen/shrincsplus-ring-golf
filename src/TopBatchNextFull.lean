import TopBatchNextRun

/-! From full with an empty output, execute across consecutive reused
pairs, stopping at the first request for a new pair or after filtering.
The child data is given on the pure COMPLETE update of the input. -/

namespace Alias29.U2752.TopBatch.Next
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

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
