import TopBatchNextReuse

/-! A comparison consumes one right entry. Exhausting a row consumes
one more turn to reset the right cursor or enter filter. -/

namespace Alias29.U2752.TopBatch.Next
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

variable {cb : Bool} {im : Image} {b : Word} {g : Layout} {s t : MachineState} {i j : Nat} {xs : Items}

def turns (g : Layout) (i j : Nat) := (g.n+1)*(g.m-1-i) + (g.n+1-j)

theorem next_row (last : j = g.n) (more : i+1 < g.m) :
    turns g (i+1) 0 + 1 = turns g i j := by
  have eq : g.m-1-i = (g.m-1-(i+1))+1 := by omega
  unfold turns
  rw [eq,Nat.mul_succ]
  omega

theorem next_col (more : j < g.n) : turns g i (j+1) + 1 = turns g i j := by
  unfold turns
  omega

theorem preserve (e : TopCombine.Outer s t) : RegsPreserved clob s t := by
  intro q ne
  cases q <;> first
    | exact e.mode
    | exact e.kids
    | exact e.limit
    | exact e.regs _ (by decide)
    | exact absurd ne (by decide)

theorem testRight (h : Cursor g s xs i j) :
    TopCombine.rightMore s = decide (j < g.n) := by
  have hi := h.col
  have limit := g.right.2.2
  rw [TopCombine.rightMore,h.right,h.ready.ctl.kids,
    show w g.kids + 116 = w (g.kids+116) from bv_ofNat_add _ _,word_read,
    h.ready.data.rightEnd,BitVec.ult,Layout.col,Layout.col,small (by omega),small (by omega)]
  exact decide_eq_decide.mpr (by omega)

theorem pointed (s : MachineState) (q : Reg) (p : Nat) (h : s.getReg q = w p) :
    TopCombine.pointed s q = w (read s p) := by
  rw [TopCombine.pointed,h,show w p + 0 = w p from BitVec.add_zero _,word_read]

theorem compare_one_shared (c : TopCombine.Flow im b cb) (pc : s.pc = TopCombine.addrAt cb b 324)
    (h : Cursor g s xs i j) (more : j < g.n) :
    ∃ t, Steps im s 8 8 t ∧ Cursor g t xs i (j+1) ∧ RegsPreserved clob s t ∧ t.mem = s.mem ∧
      t.getReg .x17 = w (read s (g.row i)) ∧ t.getReg .x18 = w (read s (g.col j)) ∧
      t.pc = TopCombine.rowAt cb b
        (if TopCombine.label s .x29 != TopCombine.label s .x31 then 324 else 332) := by
  obtain ⟨al,_,el⟩ := g.left
  obtain ⟨ar,_,er⟩ := g.right
  have live := h.row
  have valid : TopCombine.Valid s := by
    constructor
    · rw [h.left,TopCombine.span,Layout.row,small (by omega),MEMORY_BYTES]
      constructor <;> omega
    · rw [h.right,TopCombine.span,Layout.col,small (by omega),MEMORY_BYTES]
      constructor <;> omega
    · rw [pointed _ _ _ h.left]; exact h.ready.data.left i live
    · rw [pointed _ _ _ h.right]; exact h.ready.data.right j more
  obtain ⟨t,run,here,row,inc,l,r⟩ := TopCombine.compare_shared c pc h.ready.ctl.kidsSpan
    (by rw [testRight h,decide_eq_true more]) valid
  rw [pointed _ _ _ h.left] at l
  rw [pointed _ _ _ h.right] at r
  have reg := preserve row.toOuter
  refine ⟨t,run,⟨h.ready.move reg row.mem,h.room,live,more,row.left.trans h.left,?_⟩,
    reg,row.mem,l,r,here⟩
  rw [inc,h.right, Layout.col, Layout.col,
    show w (g.q+4*j) + 4 = w (g.q+4*j+4) from bv_ofNat_add _ _, Nat.mul_succ,Nat.add_assoc]

theorem compare_one (c : BatchImage im b) (pc : s.pc = TopCombine.loc b 324)
    (h : Cursor g s xs i j) (more : j < g.n) :
    ∃ t, Steps im s 8 8 t ∧ Cursor g t xs i (j+1) ∧ RegsPreserved clob s t ∧ t.mem = s.mem ∧
      t.getReg .x17 = w (read s (g.row i)) ∧ t.getReg .x18 = w (read s (g.col j)) ∧
      t.pc = TopCombine.loc b
        (if TopCombine.label s .x29 != TopCombine.label s .x31 then 324 else 332) :=
  compare_one_shared c.combine.flow pc h more

theorem end_row_shared (c : TopCombine.Flow im b cb) (pc : s.pc = TopCombine.addrAt cb b 324)
    (h : Cursor g s xs i j) (last : j = g.n) :
    ∃ t, RegsPreserved clob s t ∧ t.mem = s.mem ∧
      ((i+1 = g.m ∧ Steps im s 5 5 t ∧ t.pc = TopCombine.addrAt cb b 351 ∧ Ready g t xs) ∨
       (i+1 < g.m ∧ Steps im s 6 6 t ∧ t.pc = TopCombine.addrAt cb b 324 ∧ Cursor g t xs (i+1) 0)) := by
  obtain ⟨u,st,here,e,inc⟩ := TopCombine.end_right_shared c pc h.ready.ctl.kidsSpan
    (by rw [testRight h,last]; simp)
  have pos : u.getReg .x29 = w (g.row (i+1)) := by
    rw [inc,h.left,Layout.row,Layout.row,
      show w (g.l+4*i) + 4 = w (g.l+4*i+4) from bv_ofNat_add _ _,Nat.mul_succ,Nat.add_assoc]
  have a := h.ready.move (preserve e) e.mem
  have live := h.row
  have bound := g.left.2.2
  have test : TopCombine.leftMore u = decide (i+1 < g.m) := by
    rw [TopCombine.leftMore,pos,a.ctl.limit,BitVec.ult,Layout.row,Layout.row,
      small (by omega),small (by omega)]
    exact decide_eq_decide.mpr (by omega)
  by_cases more : i+1 < g.m
  · obtain ⟨v,run,next,keep,left,right⟩ := TopCombine.begin_right_shared c here
      (by rw [test,decide_eq_true more]) a.ctl.kidsSpan
    have both := e.trans keep
    have reg := preserve both
    refine ⟨v,reg,both.mem,.inr ⟨more,st.trans run,next,
      h.ready.move reg both.mem,h.room,more,Nat.zero_le _,left.trans pos,?_⟩⟩
    rw [right,a.ctl.kids,show w g.kids + 112 = w (g.kids+112) from bv_ofNat_add _ _,
      word_read,a.data.rightStart,Layout.col,Nat.mul_zero,Nat.add_zero]
  · have finish := TopCombine.end_left_shared c here (by rw [test,decide_eq_false more])
    have reg : RegsPreserved clob s (u.setPC (TopCombine.addrAt cb b 351)) := fun q ne => preserve e q ne
    exact ⟨_,reg,e.mem,.inl ⟨by omega,st.trans finish,rfl,h.ready.move reg e.mem⟩⟩

theorem end_row (c : BatchImage im b) (pc : s.pc = TopCombine.loc b 324)
    (h : Cursor g s xs i j) (last : j = g.n) :
    ∃ t, RegsPreserved clob s t ∧ t.mem = s.mem ∧
      ((i+1 = g.m ∧ Steps im s 5 5 t ∧ t.pc = TopCombine.loc b 351 ∧ Ready g t xs) ∨
       (i+1 < g.m ∧ Steps im s 6 6 t ∧ t.pc = TopCombine.loc b 324 ∧ Cursor g t xs (i+1) 0)) :=
  end_row_shared c.combine.flow pc h last

end Alias29.U2752.TopBatch.Next
