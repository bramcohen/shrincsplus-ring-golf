import TopBatchNextStep

/-! The bounded continuation from right_out. Every recursive step
consumes one comparison or a row ending. A pending new pair stops
before matched. Both normal exits from the scan include filtering. -/

namespace Alias29.U2752.TopBatch.Next
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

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

end Alias29.U2752.TopBatch.Next
