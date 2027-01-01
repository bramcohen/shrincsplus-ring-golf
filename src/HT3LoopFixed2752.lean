import HT3LoopFull2752
import LeafAllChain
import TreeLeafFixed2752

/-! Run one nonroot internal batch under a single answer function.
The HASH call has a fixed charge of 14 steps and 143 cycles. Its answer selects
the next table and the remaining cost of this execution. -/
namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items w small read_congr completed filterCost)
open TopBatch.Next (Ready Cursor turns preserve Action)
open TopCombine (loc)
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1600000

variable {mode : Mode} {hash : Hash} {b : Word} {s t u : MachineState} {g : Layout}
variable {p m n i j k fuel : Nat} {xs ys : Items}

private def Fixed (mode : Mode) (hash : Hash) (b : Word) (g : Layout) (p m n fuel : Nat)
    (s : MachineState) (xs : Items) : Prop :=
  ∃ t ys c, Post mode.image b g p m n fuel s xs t ys c ∧
    Runs mode hash s t c.steps c.cycles c.blocks

private theorem finish_fixed (code : Matched.Blocks mode.image b) (pc : s.pc = loc b 351)
    (v : Ready g s xs) (fields : Fields g p m n s) (fuel : Nat) :
    Fixed mode hash b g p m n fuel s xs := by
  obtain ⟨t,run,le,done,_,frame⟩ := TopBatch.Next.finish code.batch v pc
  refine ⟨t,xs,⟨filterCost s g.f xs,filterCost s g.f xs,0,0⟩,?_,LeafAll.steps run⟩
  have x6 := done.regs .x6 (by decide)
  have keep : RegsPreserved changed s t :=
    fun q ne => done.regs q (fun e => ne
      ((by decide : ∀ r ∈ [Reg.x4,.x7,.x8,.x9,.x13,.x14,.x15],r ∈ changed) _ e))
  refine ⟨⟨by rw [done.pc,x6,TopBatch.combinePC],done.cursor,
    by rw [done.mode,v.ctl.mode,x6],done.used,done.data,v.size,?_,rfl,rfl⟩,
    keep,ordinary frame,Nat.zero_le _,?_,.finish pc v fields run done⟩
  · have := g.frame.2.1
    have := g.frame.2.2
    have := g.children.2
    have := g.slots.2
    have := g.array.2
    exact (frame _ ⟨by omega,by omega⟩ (by omega) (by omega)).trans fields.endEq
  · change filterCost s g.f xs ≤ price g fuel 0
    unfold price
    omega

private theorem advance_fixed (pc : s.pc = loc b 324) (v : Live g p m n s xs i j)
    (run : Steps mode.image s k k u) (le : k ≤ 7*g.r+16) (action : Action g s xs i j ys k)
    (regs : RegsPreserved TopBatch.Next.clob s u) (frame : Keep g s u)
    (cont : Fixed mode hash b g p m n fuel u ys) : Fixed mode hash b g p m n (fuel+1) s xs := by
  obtain ⟨t,zs,c,out,tail⟩ := cont
  have size := action.extendsList.length_le
  refine ⟨t,zs,(ExecCost.mk k k 0 0).add c,?_,LeafAll.join (LeafAll.steps run) tail⟩
  have cy := out.cycles
  have limit := out.blocks
  have bound := out.bound
  refine ⟨⟨out.pc,out.cursor,out.mode,out.used,out.output,out.size,?_,?_,?_⟩,
    regs.trans out.regs (by decide) (fun _ e => e),frame.trans out.frame,?_,?_,
    .turn pc v run action out.trace⟩
  · simpa only [ExecCost.add,Nat.zero_add] using out.endEq
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add]; rw [out.calls]
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add,Nat.zero_add]
    unfold price at bound ⊢
    rw [Nat.mul_succ]; omega

private theorem issue_fixed (code : Matched.Blocks mode.image b) (pc : s.pc = loc b 240)
    (pair : TopHash.PairReady s) (h : Bounds g p m) (v : Live g p m n s xs i j)
    (cont : ∀ (u : MachineState) (ys : Items), u.pc = loc b 324 → Live g p m (n+1) u ys i j →
      Fixed mode hash b g p m (n+1) fuel u ys) :
    Fixed mode hash b g p m n fuel s xs := by
  have here : s.pc = loc b 206 + 136 := by rw [pc,loc,loc,BitVec.add_assoc]; rfl
  have call := pair.call code.hash here
  let a := hash (TopHash.packet (TopHash.pairWords s))
  obtain ⟨_,path,rfl⟩ := TreeLeaf.fixed_prefix (cost := ⟨14,143,1,1⟩)
    (P := fun t x => t = writeHash (TopHash.pairState s (loc b 206)) x) call.sim hash
  have query : Runs mode hash s (writeHash (TopHash.pairState s (loc b 206)) a) 14 143 1 := path
  obtain ⟨u,k,st,le,saved,cost⟩ := reply code pc pair h v a
  obtain ⟨frame,ready,fields,limit,result⟩ := updated h v saved
  have after : Fixed mode hash b g p m (n+1) fuel u (refresh u xs (g.a+32*n)) := by
    rcases result with ⟨next,cur⟩ | ⟨next,_⟩
    · exact cont _ _ next ⟨cur,fields,limit⟩
    · exact finish_fixed code next ready fields fuel
  obtain ⟨t,ys,c,out,tail⟩ := after
  refine ⟨t,ys,(ExecCost.mk 14 143 1 1).add ((ExecCost.mk k (k+18) 0 0).add c),?_,
    LeafAll.join query (LeafAll.join (LeafAll.steps st) tail)⟩
  have room := v.cur.room
  have count := out.blocks
  rw [refresh_length] at count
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

private theorem run_fixed (code : Matched.Blocks mode.image b) (pc : s.pc = loc b 324)
    (h : Bounds g p m) (v : Live g p m n s xs i j) (le : turns g i j ≤ fuel) :
    Fixed mode hash b g p m n fuel s xs := by
  induction fuel generalizing s xs n i j with
  | zero =>
    have := v.cur.col
    unfold turns at le; omega
  | succ fuel ih =>
    obtain ⟨u,ys,k,st,bound,action,regs,frame,dest⟩ := step code pc h v
    refine advance_fixed pc v st bound action regs frame ?_
    cases dest with
    | again here live count drop => exact ih here live (by omega)
    | done here ready fields => exact finish_fixed code here ready fields fuel
    | request here pair live right _ =>
      have drop := TopBatch.Next.next_col (i := i) right
      exact issue_fixed code here pair h live (fun _ _ next cur => ih next cur (by omega))

private theorem begin_fixed (code : Matched.Blocks mode.image b) (pc : s.pc = loc b 300)
    (h : Input g p m s) :
    ∃ t, Steps mode.image s (setup g) (setup g) t ∧ RegsPreserved TopCombine.scratch s t ∧
      t.mem = (completed s g.f).mem ∧ Fixed mode hash b g p m g.r (comparisons g) t [] := by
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
    rw [setup,if_pos live,← turns0]
    exact ⟨v,st.trans init,both,same,run_fixed code next h.toBounds first le_rfl⟩
  · have jump := TopCombine.end_left code.batch.combine here (by rw [test,decide_eq_false live])
    let v := u.setPC (loc b 351)
    have buf : Ready g v [] := ready.move (fun _ _ => rfl) rfl
    have regs : RegsPreserved TopCombine.scratch s v := reg
    rw [setup,if_neg live]
    exact ⟨v,st.trans jump,regs,mem,finish_fixed code rfl buf (h.fields regs mem) _⟩

/-- For each fixed HASH, the table, flags, survivors and actual charges
in the batch postcondition belong to the same executable path. -/
theorem full_fixed (code : Matched.Blocks mode.image b) (pc : s.pc = loc b 300)
    (h : Input g p m s) (hash : Hash) :
    ∃ t ys c, Batch mode.image b g p m s t ys c ∧ Runs mode hash s t c.steps c.cycles c.blocks := by
  obtain ⟨u,st,regs,mem,t,ys,c,out,tail⟩ := begin_fixed (hash := hash) code pc h
  refine ⟨t,ys,(ExecCost.mk (setup g) (setup g) 0 0).add c,?_,LeafAll.join (LeafAll.steps st) tail⟩
  have frame : Keep g (completed s g.f) t :=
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
  · simp only [ExecCost.add,Nat.zero_add,budget]
    exact Nat.add_le_add_left out.bound _

theorem keygen_fixed (pc : s.pc = 0x15f8) (h : Input g p m s) (hash : Hash) :
    ∃ t ys c, Batch Keygen.Image2752.image 0x1148 g p m s t ys c ∧
      Runs .keygen hash s t c.steps c.cycles c.blocks :=
  full_fixed (mode := .keygen) Matched.keygen pc h hash

theorem signer_fixed (pc : s.pc = 0x5cb8) (h : Input g p m s) (hash : Hash) :
    ∃ t ys c, Batch Signer.image 0x5808 g p m s t ys c ∧
      Runs .sign hash s t c.steps c.cycles c.blocks :=
  full_fixed (mode := .sign) Matched.signer pc h hash

#print axioms run_fixed
#print axioms full_fixed
#print axioms keygen_fixed
#print axioms signer_fixed
end Alias29.U2752.HT3.Loop
