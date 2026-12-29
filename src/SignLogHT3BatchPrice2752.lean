import SignLogHT3BatchTurn2752
import SignLogHT3FixedBatch2752

/-! See docs/reduction/SignLogHT3BatchPrice2752.md. Adapted from SignLogHT3FixedBatch2752. -/
namespace Alias29.U2752.HT3.FixedBatch.Slot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items filterCost)
open TopCombine (loc)
open Loop (Layout Bounds Live Post price)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1350000

variable {im : Image} {b : Word} {s t : MachineState} {g : Loop.Layout}
variable {p m n i j k w fuel limit : Nat} {xs ys : Items}
variable {P Q : MachineState → Items → ExecCost → Prop}

def allowance (g : Loop.Layout) (fuel slots : Nat) :=
  8*fuel + (7*g.r+8 + (7*(g.r+g.cap)+58))*slots + (8*g.cap+10)

theorem fits {x y : Nat} (le : k ≤ 7*g.r+16) (small : k ≤ 8 ∨ x < y)
    (mono : x ≤ y) (bound : y ≤ g.cap) :
    k + allowance g fuel (g.cap-y) ≤ allowance g (fuel+1) (g.cap-x) := by
  unfold allowance
  rcases small with cheap | grows
  · have := Nat.mul_le_mul_left (7*g.r+8+(7*(g.r+g.cap)+58))
      (show g.cap-y ≤ g.cap-x by omega)
    omega
  · have e := Nat.mul_le_mul_left (7*g.r+8+(7*(g.r+g.cap)+58))
      (show g.cap-y+1 ≤ g.cap-x by omega)
    rw [Nat.mul_succ] at e
    omega

abbrev Walk (im : Image) (b : Word) (g : Loop.Layout) (p m n fuel : Nat)
    (s : MachineState) (xs : Items) :=
  Reports im s (allowance g fuel (g.cap-xs.length)) (Post im b g p m n fuel s xs)

theorem filter (code : Matched.Blocks im b) (pc : s.pc = loc b 351)
    (v : TopBatch.Next.Ready g s xs) (fields : Loop.Fields g p m n s) (fuel : Nat) :
    Walk im b g p m n fuel s xs := by
  obtain ⟨t,run,le,done,_,frame⟩ := TopBatch.Next.finish code.batch v pc
  have x6 := done.regs .x6 (by decide)
  have keep : RegsPreserved Loop.changed s t :=
    fun q ne => done.regs q (fun e => ne
      ((by decide : ∀ r ∈ [Reg.x4,.x7,.x8,.x9,.x13,.x14,.x15],r ∈ Loop.changed) _ e))
  refine Reports.endAt (xs := xs) run (by unfold allowance; omega) ?_
  refine ⟨⟨by rw [done.pc,x6,TopBatch.combinePC],done.cursor,
    by rw [done.mode,v.ctl.mode,x6],done.used,done.data,v.size,?_,rfl,rfl⟩,
    keep,Loop.ordinary frame,Nat.zero_le _,?_,.finish pc v fields run done⟩
  · have := g.frame.2.1
    have := g.frame.2.2
    have := g.children.2
    have := g.slots.2
    have := g.array.2
    exact (frame _ ⟨by omega,by omega⟩ (by omega) (by omega)).trans fields.endEq
  · change filterCost s g.f xs ≤ price g fuel 0
    unfold price; omega

theorem turn {budget : Nat} (pc : s.pc = loc b 324) (v : Live g p m n s xs i j)
    (run : Steps im s k k t) (le : k ≤ 7*g.r+16) (act : TopBatch.Next.Action g s xs i j ys k)
    (regs : RegsPreserved TopBatch.Next.clob s t) (frame : Loop.Keep g s t)
    (cont : Reports im t budget (Post im b g p m n fuel t ys))
    (fit : k+budget ≤ allowance g (fuel+1) (g.cap-xs.length)) : Walk im b g p m n (fuel+1) s xs := by
  have size := act.extendsList.length_le
  refine Reports.before run cont fit ?_
  intro u zs c out
  have cy := out.cycles
  have limit := out.blocks
  have bound := out.bound
  refine ⟨⟨out.pc,out.cursor,out.mode,out.used,out.output,out.size,?_,?_,?_⟩,
    regs.trans out.regs (by decide) (fun _ e => e),frame.trans out.frame,?_,?_,
    .turn pc v run act out.trace⟩
  · simpa only [ExecCost.add,Nat.zero_add] using out.endEq
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add]; rw [out.calls]
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add,Nat.zero_add]
    unfold price at bound ⊢
    rw [Nat.mul_succ]; omega

#print axioms fits
#print axioms filter
#print axioms turn
end Alias29.U2752.HT3.FixedBatch.Slot

namespace Alias29.U2752.HT3.FixedBatch.Slot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items w small read_congr completed)
open TopBatch.Next (Ready Cursor turns preserve)
open TopCombine (loc)
open Loop (Layout Bounds Live Post price setup comparisons)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1600000

variable {im : Image} {b : Word} {s : MachineState} {g : Loop.Layout}
variable {p m n i j fuel : Nat} {xs : Items}

theorem request (code : Matched.Blocks im b) (pc : s.pc = loc b 240) (pair : TopHash.PairReady s)
    (h : Bounds g p m) (v : Live g p m n s xs i j)
    (cont : ∀ (u : MachineState) (ys : Items), u.pc = loc b 324 → Live g p m (n+1) u ys i j →
      Walk im b g p m (n+1) fuel u ys) :
    Reports im s (14+(7*(g.r+g.cap)+44 + allowance g fuel (g.cap-(xs.length+1))))
      (Post im b g p m n fuel s xs) := by
  have here : s.pc = loc b 206 + 136 := by rw [pc,loc,loc,BitVec.add_assoc]; rfl
  have call := pair.call code.hash here
  have room := v.cur.room
  let budget := 7*(g.r+g.cap)+44 + allowance g fuel (g.cap-(xs.length+1))
  refine Reports.ask call (limit := budget) le_rfl ?_
  intro a
  obtain ⟨u,k,st,le,saved,cost⟩ := Loop.reply code pc pair h v a
  obtain ⟨frame,ready,fields,limit,result⟩ := Loop.updated h v saved
  have after : Walk im b g p m (n+1) fuel u (Loop.refresh u xs (g.a+32*n)) := by
    rcases result with ⟨next,cur⟩ | ⟨next,_⟩
    · exact cont _ _ next ⟨cur,fields,limit⟩
    · exact filter code next ready fields fuel
  refine Reports.before st after ?_ ?_
  · rw [Loop.refresh_length]; exact Nat.add_le_add_right le _
  intro t ys c out
  have count := out.blocks
  rw [Loop.refresh_length] at count
  have eq := out.endEq
  have cy := out.cycles
  have bound := out.bound
  refine ⟨⟨out.pc,out.cursor,out.mode,out.used,out.output,out.size,?_,?_,?_⟩,
    saved.regs.trans out.regs (by decide) (fun _ e => e),frame.trans out.frame,?_,?_,
    .insert pc v pair call a st saved cost out.trace⟩
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add]; rw [out.calls]
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add,Nat.zero_add]
    unfold price at bound ⊢
    rw [Nat.add_comm 1 c.blocks,Nat.mul_succ]; omega

theorem walk (code : Matched.Blocks im b) (pc : s.pc = loc b 324)
    (h : Bounds g p m) (v : Live g p m n s xs i j) (le : turns g i j ≤ fuel) :
    Walk im b g p m n fuel s xs := by
  induction fuel generalizing s xs n i j with
  | zero =>
    have := v.cur.col
    unfold turns at le; omega
  | succ fuel ih =>
    obtain ⟨u,ys,k,st,bound,action,regs,frame,dest⟩ := Loop.pricedStep code pc h v
    cases dest with
    | again here live count drop bill =>
      exact turn pc v st bound action regs frame (ih here live (by omega))
        (fits bound bill count live.cur.ready.size)
    | done here ready fields bill =>
      exact turn pc v st bound action regs frame (filter code here ready fields fuel)
        (fits bound bill action.extendsList.length_le ready.size)
    | request here pair live right =>
      have drop := TopBatch.Next.next_col (i := i) right
      refine turn pc v st bound action regs frame
        (request code here pair h live (fun _ _ next cur => ih next cur (by omega))) ?_
      have room := v.cur.room
      unfold allowance
      rw [show g.cap-xs.length = g.cap-(xs.length+1)+1 by omega,
        Nat.mul_succ _ (g.cap-(xs.length+1))]
      omega

theorem begin_walk (code : Matched.Blocks im b) (pc : s.pc = loc b 300) (h : Loop.Input g p m s) :
    ∃ t, Steps im s (setup g) (setup g) t ∧ RegsPreserved TopCombine.scratch s t ∧
      t.mem = (completed s g.f).mem ∧ Walk im b g p m g.r (comparisons g) t [] := by
  obtain ⟨u,st,here,ready,reg,mem,cur⟩ := TopBatch.Next.load code.batch pc h.initial
  have bound := g.left.2.2
  have test : TopCombine.leftMore u = decide (0 < g.m) := by
    rw [TopCombine.leftMore,cur,ready.ctl.limit,BitVec.ult,TopBatch.Next.Layout.row,
      small (by omega),small (by omega)]
    exact decide_eq_decide.mpr (by omega)
  by_cases live : 0 < g.m
  · obtain ⟨v,init,next,e,left,right⟩ := TopCombine.begin_right code.batch.combine here
      (by rw [test,decide_eq_true live]) ready.ctl.kidsSpan
    rw [ready.ctl.kids,show w g.kids + 112 = w (g.kids+112) from bv_ofNat_add _ _,
      TopBatch.word_read,ready.data.rightStart] at right
    have start : Cursor g v [] 0 0 :=
      ⟨ready.move (preserve e) e.mem,h.capacity,live,Nat.zero_le _,left.trans cur,right⟩
    have both := reg.trans e.regs (c := TopCombine.scratch) (fun _ e => e) (fun _ e => e)
    have same := e.mem.trans mem
    have first : Live g p m g.r v [] 0 0 := ⟨start,h.fields both same,le_rfl⟩
    have turns0 : turns g 0 0 = comparisons g := by
      unfold turns comparisons
      rw [Nat.sub_zero,Nat.sub_zero,← Nat.mul_succ,show (g.m-1).succ = g.m by omega]
    rw [setup,if_pos live]
    exact ⟨v,st.trans init,both,same,walk code next h.toBounds first turns0.le⟩
  · have jump := TopCombine.end_left code.batch.combine here (by rw [test,decide_eq_false live])
    let v := u.setPC (loc b 351)
    have buf : Ready g v [] := ready.move (fun _ _ => rfl) rfl
    have regs : RegsPreserved TopCombine.scratch s v := reg
    rw [setup,if_neg live]
    exact ⟨v,st.trans jump,regs,mem,filter code rfl buf (h.fields regs mem) _⟩

theorem batch (code : Matched.Blocks im b) (pc : s.pc = loc b 300) (h : Loop.Input g p m s) :
    Reports im s (setup g + allowance g (comparisons g) g.cap) (Loop.Batch im b g p m s) := by
  obtain ⟨u,st,regs,mem,sim⟩ := begin_walk code pc h
  refine Reports.before st sim le_rfl ?_
  intro t ys c out
  have frame : Loop.Keep g (completed s g.f) t :=
    fun z valid pkt ne used away => (out.frame z valid pkt ne used away).trans (read_congr mem _)
  refine ⟨⟨out.pc,out.cursor,out.mode,out.used,out.output,out.size,?_,?_,?_⟩,
    regs.trans out.regs (by decide) (by decide),frame,?_,out.trace.current,?_,?_,?_,
    u,c,st,out.trace,rfl⟩
  · simpa only [ExecCost.add,Nat.zero_add] using out.endEq
  · have := out.cycles
    simp only [ExecCost.add]; omega
  · simp only [ExecCost.add]; rw [out.calls]
  · have := h.parent.1
    have := h.parent.2.2
    have := g.frame.2.1
    have := g.frame.2.2
    have := g.children.2
    have := g.slots.2
    have := g.array.2
    exact (frame _ ⟨by omega,by omega⟩ (by omega) (by omega) (by omega) (by omega)).trans
      h.initial.data.complete
  · simp only [ExecCost.add,Nat.zero_add]
    exact out.trace.order le_rfl
  · simp only [ExecCost.add,Nat.zero_add]
    exact out.blocks
  · simp only [ExecCost.add,Nat.zero_add,Loop.budget]
    exact Nat.add_le_add_left out.bound _

#print axioms request
#print axioms walk
#print axioms batch
end Alias29.U2752.HT3.FixedBatch.Slot
