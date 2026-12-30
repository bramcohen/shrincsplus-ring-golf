import SignLogHT3RecordOrder2752

/-! See docs/reduction/SignLogHT3RecordStart2752.md. Adapted from SignLogHT3CursorStart2752. -/
namespace Alias29.U2752.HT3.PendingRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read w small survivors read_congr)
open TopCombine (loc)
open Before (AtTwo Counts)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1900000

variable {s t u v : MachineState} {im : Image} {b ra : Word}
variable {z : Counts} {n i j : Nat}

open SignerLog.HT3Walk.Bank (Grid Positioned)
open CursorCost (credit Begins selected first_mem moved)
private theorem record_order (v : AtTwo s ra z n) (a : Ready s) (h : ¬ Before.Closed s z)
    (e : TopSeek.Children s t) :
    AtTwo t ra z n ∧ Ready t ∧
    t.getReg .x13 = w (step t) ∧ step t < 2984 ∧ (t.getReg .x14 = 0 ∨ t.getReg .x14 = 1) ∧
    kid (t.getReg .x8) ∧ kid (t.getReg .x9) := by
  have mode : TopSeek.batch s = true := by rw [TopSeek.batch,v.mode]; decide
  have stepEq : step t = step s := read_congr e.mem _
  have bit : (TopSeek.field s 24 &&& (1 : Word)) =
      BitVec.setWidth 64 (BitVec.ofBool ((TopSeek.field s 24).getLsbD 0)) :=
    BitVec.and_one_eq_setWidth_ofBool_getLsbD
  have side : t.getReg .x14 = 0 ∨ t.getReg .x14 = 1 := by
    rw [e.bit,TopSeek.side,bit]
    cases (TopSeek.field s 24).getLsbD 0 <;> decide
  refine ⟨v.move e.toKept (by rw [e.frame,if_pos (by simp [mode])]),a.move e.toKept,
    by rw [e.step,v.word,stepEq]; rfl,stepEq.symm ▸ (need a h).1,side,?_⟩
  rcases v.children e with ⟨x,y⟩|⟨x,y⟩
  · exact ⟨.inl x,.inr y⟩
  · exact ⟨.inr x,.inl y⟩

theorem record_prepare (code : Matched.Blocks im b) (pc : s.pc = loc b 141)
    (v : AtTwo s ra z n) (a : Ready s) (h : ¬ Before.Closed s z) (grid : Grid s 2) :
    ∃ t k, Steps im s k k t ∧ k ≤ 26 ∧ TopSeek.Kept s t ∧ AtTwo t ra z n ∧ Ready t ∧
      step t = step s ∧ (t.pc = loc b 300 ∨ (t.pc = TopSeek.loc (loc b 141) 24 ∧ Row t ∧ Positioned t 2 ∧
        Begins 0x92100 (step t) t (credit 0x92100 (step s) (cur s) s))) := by
  obtain ⟨u,x,here,p,kept⟩ := TopSeek.seek code.scan pc
    (by rw [v.frame]; unfold TopSeek.Span; decide)
  have diff : TopSeek.root s ≠ true := by rw [TopSeek.root,v.frame,v.control.root]; decide
  have space : TopSeek.full s ≠ true := fun eq => h (.inl (v.full.mp eq))
  rw [TopSeek.seekCost,if_neg diff,if_neg space] at x
  rw [TopSeek.seekPC,if_neg diff,if_neg space,if_neg v.noTip] at here
  have frame := v.move kept p
  have data := a.move kept
  obtain ⟨r,y,next,e⟩ := TopSeek.join code.scan here
    (by rw [frame.frame]; unfold TopSeek.Span; decide)
  have openU : ¬ Before.Closed u z := by
    have reverse : Before.Outside u s := fun q _ _ _ _ _ _ _ => read_congr kept.mem.symm q
    exact fun bad => h (reverse.closed bad)
  obtain ⟨f,d,idx,lt,bit,left,right⟩ := record_order frame data openU e
  have mode : TopSeek.batch u = true := by rw [TopSeek.batch,frame.mode]; decide
  have ord := SignerLog.HT3Walk.Bank.order (j := 2) e
    ((frame.word 16).trans (congrArg w frame.headers.kids2))
  have orig := CursorCost.selected (s := u) (kid := 0x92100) (i := step u)
    ((frame.word 16).trans (congrArg w frame.headers.kids2)) (frame.word 24) (by decide) (by decide)
  have base : (TopSeek.startAt r .x8).toNat = CursorCost.start 0x92100 (step u) u := by
    rw [TopSeek.startAt,e.partner,first_mem e.mem]; exact orig
  have eq : step r = step s := read_congr (e.mem.trans kept.mem) _
  by_cases live : TopSeek.live u = true
  · rw [TopSeek.joinCost,if_pos live] at y
    rw [TopSeek.joinPC,if_pos live] at next
    have val : r.getReg .x16 = w (cur u) := e.cursor.trans (frame.word 28)
    have pos := data.cursor.resolve_left (by
      intro zero
      have no : TopSeek.field u 28 = 0 := (frame.word 28).trans (congrArg w zero)
      rw [TopSeek.live,no] at live
      contradiction)
    have gr : Grid u 2 := by
      simp only [Grid,CursorCost.start,read_congr kept.mem]
      exact grid
    have pinned := ord.resume gr base (by rw [val]; exact small pos.2.2.2) (by change cur u ≠ 0; have := pos.2.1; omega)
    refine ⟨r,_,x.trans y,by decide,kept.trans e.toKept,f,d,eq,
      .inr ⟨next,⟨idx,lt,bit,left,right,?_⟩,pinned,?_⟩⟩
    · rw [val,small pos.2.2.2]; exact pos.2
    · have ne : cur u ≠ 0 := by have := pos.2.1; omega
      have eq1 : step s = step u := read_congr kept.mem.symm _
      have eq2 : cur s = cur u := read_congr kept.mem.symm _
      unfold Begins credit CursorCost.reserve
      rw [base,eq,eq1,eq2,moved e.mem,moved kept.mem.symm,if_neg ne,val,small pos.2.2.2]
      exact ⟨rfl,le_rfl⟩
  rw [TopSeek.joinCost,if_neg live,if_pos mode] at y
  rw [TopSeek.joinPC,if_neg live,if_pos mode] at next
  obtain ⟨t,wit,dest,row,ptr,_⟩ := TopSeek.batch_draw code.scan next left.span right.span
  have st : step t = step r := read_congr row.mem _
  refine ⟨t,_,(x.trans y).trans wit,by split <;> decide,kept.trans (e.toKept.trans row.toKept),f.move row.toKept row.frame,
    d.move row.toKept,st.trans eq,?_⟩
  by_cases done : TopSeek.done r = true
  · rw [if_pos done] at dest
    left
    rw [dest,TopSeek.loc,loc,loc,BitVec.add_assoc]; rfl
  · rw [if_neg done] at dest
    refine .inr ⟨dest,⟨row.step.trans (idx.trans (congrArg w st.symm)),st.symm ▸ lt,
      by rw [row.side]; exact bit,by rw [row.other]; exact left,by rw [row.draw]; exact right,
      by rw [ptr]; exact (kid.words d _ left).1⟩,ord.fresh row ptr,?_⟩
    have eq1 : step t = step u := read_congr (row.mem.trans e.mem) _
    unfold Begins
    rw [TopSeek.startAt,row.other,first_mem row.mem,ptr,eq1,moved (row.mem.trans e.mem)]
    exact ⟨base,by simp [TopSeek.startAt]⟩

#print axioms record_prepare
end Alias29.U2752.HT3.PendingRead

namespace Alias29.U2752.HT3.Resume
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (read w small read_congr)
open TopCombine (loc)
open PendingRead (Run)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1400000

variable {s t u : MachineState} {im : Image} {b ra : Word}
variable {l : Level} {n i : Nat}

open SignerLog.HT3Walk.Bank (Grid Positioned)
open CursorCost (credit Begins selected first_mem moved)
private theorem record_order (v : Active l s ra n) (e : TopSeek.Children s t) :
    Child l (t.getReg .x8) ∧ Child l (t.getReg .x9) ∧
    (t.getReg .x14 = 0 ∨ t.getReg .x14 = 1) ∧ TopSeek.total t = total l s := by
  have bit : TopSeek.side (TopSeek.field s 24) = 0 ∨ TopSeek.side (TopSeek.field s 24) = 1 := by
    have low : (TopSeek.field s 24 &&& (1 : Word)) =
        BitVec.setWidth 64 (BitVec.ofBool ((TopSeek.field s 24).getLsbD 0)) :=
      BitVec.and_one_eq_setWidth_ofBool_getLsbD
    rw [TopSeek.side,low]
    cases (TopSeek.field s 24).getLsbD 0 <;> decide
  have kids : TopSeek.field s 16 = w l.kid := (v.word 16).trans (congrArg w v.header.kids)
  have pair : (t.getReg .x8 = w l.kid ∧ t.getReg .x9 = w (l.kid+64)) ∨
      (t.getReg .x8 = w (l.kid+64) ∧ t.getReg .x9 = w l.kid) := by
    rw [e.partner,e.drawn,TopSeek.other,TopSeek.draw,kids,TopSeek.offset]
    rcases bit with h|h <;> rw [h] <;> cases l <;> decide
  have rd (p i : Nat) (h : p = l.kid ∨ p = l.kid+64) :
      TopSeek.word t (w p) i = w (read s (p+i)) := by
    rcases h with rfl|rfl <;>
      exact (Loop.field _ _ (by cases l <;> decide) (by cases l <;> decide) _).trans
        (congrArg w (read_congr e.mem _))
  have assoc (x y z : Word) : x + y - z = x + (y-z) := by
    rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  refine ⟨?_,?_,by rw [e.bit]; exact bit,?_⟩
  · rcases pair with ⟨x,_⟩|⟨x,_⟩; exact .inl x; exact .inr x
  · rcases pair with ⟨_,y⟩|⟨_,y⟩; exact .inr y; exact .inl y
  unfold TopSeek.total TopSeek.complete TopSeek.startAt total
  rw [TopSeek.first_eq,TopSeek.first_eq]
  rcases pair with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y,rd _ 44 (.inl rfl),rd _ 0 (.inl rfl),
    rd _ 44 (.inr rfl),rd _ 0 (.inr rfl),assoc]
  · rfl
  · rw [BitVec.add_comm]; rfl

def Level.node : Level → Nat | .three => 3 | .four => 4

theorem record_prepare (code : Matched.Blocks im b) (pc : s.pc = loc b 141)
    (v : Active l s ra n) (grid : Grid s l.node) :
    ∃ t k, Steps im s k k t ∧ k ≤ 26 ∧ TopSeek.Kept s t ∧
      t.getReg .x4 = s.getReg .x4 ∧ (t.pc = loc b 300 ∨ (t.pc = TopSeek.loc (loc b 141) 24 ∧ Row l t ∧
        n < l.cap ∧ Positioned t l.node ∧ Begins l.kid (step l t) t (credit l.kid (step l s) (cur l s) s))) := by
  obtain ⟨u,x,here,p,keep⟩ := TopSeek.seek code.scan pc v.span
  have nr : TopSeek.root s ≠ true := by
    rw [TopSeek.root,v.frame,v.control.root]; cases l <;> decide
  rw [TopSeek.seekCost,if_neg nr] at x
  rw [TopSeek.seekPC,if_neg nr] at here
  by_cases cap : TopSeek.full s = true
  · rw [if_pos cap] at x here
    refine ⟨u,_,x,by decide,keep,p,.inl ?_⟩
    rw [here,TopSeek.loc,loc,loc,BitVec.add_assoc]; rfl
  have room : n < l.cap := lt_of_le_of_ne v.bound (mt v.full.mpr cap)
  have tip : TopSeek.tip s ≠ true := by
    rw [TopSeek.tip,v.word,v.header.kids]; cases l <;> decide
  rw [if_neg cap] at x here
  rw [if_neg tip] at here
  have a := v.move keep p
  obtain ⟨r,y,next,e⟩ := TopSeek.join code.scan here a.span
  obtain ⟨left,right,bit,sz⟩ := record_order a e
  have mode : TopSeek.batch u = true := by rw [TopSeek.batch,a.mode]; decide
  have ord := SignerLog.HT3Walk.Bank.order (j := l.node) e
    (((a.word 16).trans (congrArg w a.header.kids)).trans (by cases l <;> rfl))
  have orig := CursorCost.selected (s := u) (kid := l.kid) (i := step l u)
    ((a.word 16).trans (congrArg w a.header.kids)) (a.word 24)
    (by cases l <;> decide) (by cases l <;> decide)
  have base : (TopSeek.startAt r .x8).toNat = CursorCost.start l.kid (step l u) u := by
    rw [TopSeek.startAt,e.partner,first_mem e.mem]; exact orig
  have frame := e.frame
  rw [if_pos (by simp [mode])] at frame
  have idx : r.getReg .x13 = w (step l u) := e.step.trans (a.word 24)
  by_cases live : TopSeek.live u = true
  · rw [TopSeek.joinCost,if_pos live] at y
    rw [TopSeek.joinPC,if_pos live] at next
    have eq : step l r = step l u := read_congr e.mem _
    have val : r.getReg .x16 = w (cur l u) := e.cursor.trans (a.word 28)
    have pos := a.data.cursor.resolve_left (by
      intro zero
      have no : TopSeek.field u 28 = 0 := (a.word 28).trans (congrArg w zero)
      rw [TopSeek.live,no] at live
      contradiction)
    have gr : Grid u l.node := by
      simp only [Grid,CursorCost.start,read_congr keep.mem]
      exact grid
    have pinned : Positioned r l.node := by
      have ne : cur l u ≠ 0 := by have := pos.2.1; omega
      have ptr : (r.getReg .x16).toNat = cur l u := by rw [val,small pos.2.2.2]
      apply ord.resume gr
      · cases l <;> exact base
      · cases l <;> exact ptr
      · cases l <;> exact ne
    refine ⟨r,_,x.trans y,by decide,keep.trans e.toKept,frame.trans p,
      .inr ⟨next,⟨by rw [eq,idx],by rw [eq]; exact pos.1,bit,left,right,?_⟩,room,pinned,?_⟩⟩
    · rw [val,small pos.2.2.2]; exact pos.2
    · have ne : cur l u ≠ 0 := by have := pos.2.1; omega
      have eq1 : step l s = step l u := read_congr keep.mem.symm _
      have eq2 : cur l s = cur l u := read_congr keep.mem.symm _
      unfold Begins credit CursorCost.reserve
      rw [base,eq,eq1,eq2,moved e.mem,moved keep.mem.symm,if_neg ne,val,small pos.2.2.2]
      exact ⟨rfl,le_rfl⟩
  rw [TopSeek.joinCost,if_neg live,if_pos mode] at y
  rw [TopSeek.joinPC,if_neg live,if_pos mode] at next
  obtain ⟨t,q,dest,row,ptr,_⟩ := TopSeek.batch_draw code.scan next left.span right.span
  have eq : step l t = step l u := read_congr (row.mem.trans e.mem) _
  refine ⟨t,_,(x.trans y).trans q,by split <;> decide,
    keep.trans (e.toKept.trans row.toKept),row.frame.trans (frame.trans p),?_⟩
  by_cases done : TopSeek.done r = true
  · rw [if_pos done] at dest
    left
    rw [dest,TopSeek.loc,loc,loc,BitVec.add_assoc]; rfl
  rw [if_neg done] at dest
  have bound : step l u < 2984 := by
    rw [TopSeek.done,idx,sz,BitVec.ult,small (by have := a.data.bound; omega)] at done
    have := a.data.length
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,not_not] at done
    omega
  refine .inr ⟨dest,⟨by rw [eq,row.step,idx],by rw [eq]; exact bound,by rw [row.side]; exact bit,
    by rw [row.other]; exact left,by rw [row.draw]; exact right,?_⟩,room,ord.fresh row ptr,?_⟩
  · rw [ptr]
    have ok := (Child.words (a.move e.toKept frame).data.toArrays _ left).1
    exact ⟨ok.1,ok.2.1,by have := ok.2.2; omega⟩
  · unfold Begins
    rw [TopSeek.startAt,row.other,first_mem row.mem,ptr,eq,moved (row.mem.trans e.mem)]
    exact ⟨base,by simp [TopSeek.startAt]⟩

#print axioms record_prepare
end Alias29.U2752.HT3.Resume
