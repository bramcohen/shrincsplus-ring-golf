import SignLogLiveSegment2752
import HT3LoopFull2752
import SignLogHT3TaggedStep2752

/-! See docs/reduction/SignLogHT3FixedBatch2752.md. Adapted from HT3FinalState2752 and HT3FinalWalk2752. -/
namespace Alias29.U2752.HT3.FixedBatch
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

def Reports (im : Image) (s : MachineState) (limit : Nat)
    (P : MachineState → Items → ExecCost → Prop) :=
  ∀ h : Hash, ∃ t xs c o, P t xs c ∧ c.steps ≤ limit ∧
    c.cycles = o + 130*c.blocks ∧ FixedSegment im h (Eq t) s c.blocks o

theorem Reports.endAt (st : Steps im s k w t) (le : k ≤ limit)
    (out : P t xs ⟨k,w,0,0⟩) : Reports im s limit P := by
  intro h
  exact ⟨t,xs,_,w,out,le,rfl,.steps st (.next rfl)⟩

theorem Reports.before {bound : Nat} (st : Steps im s k w t) (tail : Reports im t limit P)
    (le : k+limit ≤ bound) (out : ∀ u xs c, P u xs c → Q u xs ((ExecCost.mk k w 0 0).add c)) :
    Reports im s bound Q := by
  intro h
  obtain ⟨u,zs,c,o,post,steps,price,path⟩ := tail h
  refine ⟨u,zs,_,w+o,out _ _ _ post,?_,?_,?_⟩
  · exact (Nat.add_le_add_left steps k).trans le
  · simp only [ExecCost.add,Nat.zero_add,price,Nat.add_assoc]
  · simpa only [ExecCost.add,Nat.zero_add] using FixedSegment.steps st path

theorem Reports.ask {bound : Nat} (call : TopHash.Call im s t 13 (TopHash.pairWords s))
    (le : 14+limit ≤ bound)
    (tail : ∀ a, Reports im (writeHash t a) limit
      (fun u xs c => P u xs ((ExecCost.mk 14 143 1 1).add c))) :
    Reports im s bound P := by
  intro h
  obtain ⟨u,zs,c,o,post,steps,price,path⟩ := tail (h (hashInput t)) h
  refine ⟨u,zs,_,13+o,post,?_,?_,?_⟩
  · exact (Nat.add_le_add_left steps 14).trans le
  · simp only [ExecCost.add]; omega
  · have blocks : (hashInput t).blocks = 1 := by rw [call.input]; rfl
    change FixedSegment im h (Eq u) s (1+c.blocks) (13+o)
    rw [← blocks]
    exact .steps call.prep (.hash call.op call.ports.mode call.valid path)

/-! See SignLogRetainedBatchTrace2752.md. -/
open TopBatch.Next (Ready Action)
open Loop (Fields refresh)
inductive Exact (oracle : Hash) (im : Image) (b : Word) (g : Loop.Layout) (p m : Nat) :
    Nat → MachineState → Items → MachineState → Items → ExecCost → Prop where
  | finish {n : Nat} {s t : MachineState} {xs : Items}
      (pc : s.pc = loc b 351) (ready : Ready g s xs) (fields : Fields g p m n s)
      (run : Steps im s (filterCost s g.f xs) (filterCost s g.f xs) t)
      (exit : TopBatch.Filtered (loc b 300) s t g.f g.d xs) :
      Exact oracle im b g p m n s xs t xs ⟨filterCost s g.f xs,filterCost s g.f xs,0,0⟩
  | turn {n i j k : Nat} {s u t : MachineState} {xs ys zs : Items} {c : ExecCost}
      (pc : s.pc = loc b 324) (live : Live g p m n s xs i j) (run : Steps im s k k u)
      (action : Action g s xs i j ys k) (rest : Exact oracle im b g p m n u ys t zs c) :
      Exact oracle im b g p m n s xs t zs ((ExecCost.mk k k 0 0).add c)
  | insert {n i j k : Nat} {s u t : MachineState} {xs ys : Items} {c : ExecCost}
      (pc : s.pc = loc b 240) (live : Live g p m n s xs i j) (pair : TopHash.PairReady s)
      (call : TopHash.Call im s (TopHash.pairState s (loc b 206)) 13 (TopHash.pairWords s))
      (a : BitVec 256) (actual : a = oracle (TopHash.packet (TopHash.pairWords s)))
      (tags : Loop.SameLabels s) (kept : Loop.Keep g s t)
      (reply : Steps im (writeHash (TopHash.pairState s (loc b 206)) a) k (k+18) u)
      (saved : Matched.Appended b s u a n m)
      (cost : ∃ z ≤ 7*n+8, k = 29+z+Matched.writeCost s)
      (rest : Exact oracle im b g p m (n+1) u (refresh u xs (g.a+32*n)) t ys c) :
      Exact oracle im b g p m n s xs t ys
        ((ExecCost.mk 14 143 1 1).add ((ExecCost.mk k (k+18) 0 0).add c))


def Actual (oracle : Hash) (im : Image) (b : Word) (g : Loop.Layout) (p m : Nat)
    (s t : MachineState) (ys : Items) (c : ExecCost) : Prop :=
  ∃ u d, Steps im s (Loop.setup g) (Loop.setup g) u ∧
    Exact oracle im b g p m g.r u [] t ys d ∧ c = (ExecCost.mk (Loop.setup g) (Loop.setup g) 0 0).add d

variable {oracle : Hash}

def LiveReports (oracle : Hash) (im : Image) (s : MachineState) (limit : Nat)
    (P : MachineState → Items → ExecCost → Prop) :=
  ∃ t xs c o, P t xs c ∧ c.steps ≤ limit ∧
    c.cycles = o + 130*c.blocks ∧ LiveSegment im oracle (Eq t) s c.blocks o

theorem LiveReports.endAt (st : Steps im s k w t) (le : k ≤ limit)
    (out : P t xs ⟨k,w,0,0⟩) : LiveReports oracle im s limit P := by
  exact ⟨t,xs,_,w,out,le,rfl,.steps st (.next rfl)⟩

theorem LiveReports.before {bound : Nat} (st : Steps im s k w t) (tail : LiveReports oracle im t limit P)
    (le : k+limit ≤ bound) (out : ∀ u xs c, P u xs c → Q u xs ((ExecCost.mk k w 0 0).add c)) :
    LiveReports oracle im s bound Q := by
  obtain ⟨u,zs,c,o,post,steps,price,path⟩ := tail
  refine ⟨u,zs,_,w+o,out _ _ _ post,?_,?_,?_⟩
  · exact (Nat.add_le_add_left steps k).trans le
  · simp only [ExecCost.add,Nat.zero_add,price,Nat.add_assoc]
  · simpa only [ExecCost.add,Nat.zero_add] using LiveSegment.steps st path

theorem LiveReports.ask {bound : Nat} (call : TopHash.Call im s t 13 (TopHash.pairWords s))
    (le : 14+limit ≤ bound)
    (tail : ∀ a, a = oracle (TopHash.packet (TopHash.pairWords s)) → LiveReports oracle im (writeHash t a) limit
      (fun u xs c => P u xs ((ExecCost.mk 14 143 1 1).add c))) :
    LiveReports oracle im s bound P := by
  obtain ⟨u,zs,c,o,post,steps,price,path⟩ := tail (oracle (hashInput t)) (congrArg oracle call.input)
  refine ⟨u,zs,_,13+o,post,?_,?_,?_⟩
  · exact (Nat.add_le_add_left steps 14).trans le
  · simp only [ExecCost.add]; omega
  · have blocks : (hashInput t).blocks = 1 := by rw [call.input]; rfl
    change LiveSegment im oracle (Eq u) s (1+c.blocks) (13+o)
    rw [← blocks]
    exact .steps call.prep (.hash call.op call.ports.mode call.valid path)

abbrev Walk (oracle : Hash) (im : Image) (b : Word) (g : Loop.Layout) (p m n fuel : Nat)
    (s : MachineState) (xs : Items) :=
  LiveReports oracle im s (price g fuel (g.cap-xs.length)) (fun t ys c =>
    Post im b g p m n fuel s xs t ys c ∧ Exact oracle im b g p m n s xs t ys c)

theorem filter (code : Matched.Blocks im b) (pc : s.pc = loc b 351)
    (v : TopBatch.Next.Ready g s xs) (fields : Loop.Fields g p m n s) (fuel : Nat) :
    Walk oracle im b g p m n fuel s xs := by
  obtain ⟨t,run,le,done,_,frame⟩ := TopBatch.Next.finish code.batch v pc
  have x6 := done.regs .x6 (by decide)
  have keep : RegsPreserved Loop.changed s t :=
    fun q ne => done.regs q (fun e => ne
      ((by decide : ∀ r ∈ [Reg.x4,.x7,.x8,.x9,.x13,.x14,.x15],r ∈ Loop.changed) _ e))
  refine LiveReports.endAt (xs := xs) run (by unfold price; omega) ?_
  refine ⟨?_,.finish pc v fields run done⟩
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

theorem turn (pc : s.pc = loc b 324) (v : Live g p m n s xs i j)
    (run : Steps im s k k t) (le : k ≤ 7*g.r+16) (act : TopBatch.Next.Action g s xs i j ys k)
    (regs : RegsPreserved TopBatch.Next.clob s t) (frame : Loop.Keep g s t)
    (cont : Walk oracle im b g p m n fuel t ys) : Walk oracle im b g p m n (fuel+1) s xs := by
  have size := act.extendsList.length_le
  have mono := Nat.mul_le_mul_left (7*(g.r+g.cap)+58)
    (show g.cap-ys.length ≤ g.cap-xs.length by omega)
  refine LiveReports.before run cont (by unfold price; rw [Nat.mul_succ]; omega) ?_
  rintro u zs c ⟨out,trace⟩
  refine ⟨?_,.turn pc v run act trace⟩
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

#print axioms LiveReports.ask
#print axioms filter
#print axioms turn
end Alias29.U2752.HT3.FixedBatch

namespace Alias29.U2752.HT3.FixedBatch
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
variable {oracle : Hash}
variable {p m n i j fuel : Nat} {xs : Items}

theorem request (code : Matched.Blocks im b) (pc : s.pc = loc b 240) (pair : TopHash.PairReady s)
    (h : Bounds g p m) (v : Live g p m n s xs i j)
    (tags : Loop.SameLabels s)
    (cont : ∀ (u : MachineState) (ys : Items), u.pc = loc b 324 → Live g p m (n+1) u ys i j →
      Walk oracle im b g p m (n+1) fuel u ys) :
    Walk oracle im b g p m n fuel s xs := by
  have here : s.pc = loc b 206 + 136 := by rw [pc,loc,loc,BitVec.add_assoc]; rfl
  have call := pair.call code.hash here
  have room := v.cur.room
  let budget := 7*(g.r+g.cap)+44 + price g fuel (g.cap-(xs.length+1))
  refine LiveReports.ask call (limit := budget) ?_ ?_
  · unfold budget price
    rw [show g.cap-xs.length = g.cap-(xs.length+1)+1 by omega,Nat.mul_succ]; omega
  intro a actual
  obtain ⟨u,k,st,le,saved,cost⟩ := Loop.reply code pc pair h v a
  obtain ⟨frame,ready,fields,limit,result⟩ := Loop.updated h v saved
  have after : Walk oracle im b g p m (n+1) fuel u (Loop.refresh u xs (g.a+32*n)) := by
    rcases result with ⟨next,cur⟩ | ⟨next,_⟩
    · exact cont _ _ next ⟨cur,fields,limit⟩
    · exact filter code next ready fields fuel
  refine LiveReports.before st after ?_ ?_
  · rw [Loop.refresh_length]; exact Nat.add_le_add_right le _
  rintro t ys c ⟨out,trace⟩
  refine ⟨?_,.insert pc v pair call a actual tags (frame.trans out.frame) st saved cost trace⟩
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
    Walk oracle im b g p m n fuel s xs := by
  induction fuel generalizing s xs n i j with
  | zero =>
    have := v.cur.col
    unfold turns at le; omega
  | succ fuel ih =>
    obtain ⟨u,ys,k,st,bound,action,regs,frame,dest⟩ := Loop.taggedStep code pc h v
    refine turn pc v st bound action regs frame ?_
    cases dest with
    | again here live count drop => exact ih here live (by omega)
    | done here ready fields => exact filter code here ready fields fuel
    | request here pair live right tags =>
      have drop := TopBatch.Next.next_col (i := i) right
      exact request code here pair h live tags (fun _ _ next cur => ih next cur (by omega))

theorem begin_walk (code : Matched.Blocks im b) (pc : s.pc = loc b 300) (h : Loop.Input g p m s) :
    ∃ t, Steps im s (setup g) (setup g) t ∧ RegsPreserved TopCombine.scratch s t ∧
      t.mem = (completed s g.f).mem ∧ Walk oracle im b g p m g.r (comparisons g) t [] := by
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

theorem batchLive (code : Matched.Blocks im b) (pc : s.pc = loc b 300) (h : Loop.Input g p m s) :
    ∀ oracle : Hash, LiveReports oracle im s (Loop.budget g g.cap) (fun t ys c =>
      Loop.Batch im b g p m s t ys c ∧ Actual oracle im b g p m s t ys c) := by
  intro hash
  obtain ⟨u,st,regs,mem,sim⟩ := begin_walk (oracle := hash) code pc h
  refine LiveReports.before st sim le_rfl ?_
  rintro t ys c ⟨out,trace⟩
  refine ⟨?_,u,c,st,trace,rfl⟩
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
theorem batch (code : Matched.Blocks im b) (pc : s.pc = loc b 300) (h : Loop.Input g p m s) :
    Reports im s (Loop.budget g g.cap) (Loop.Batch im b g p m s) := by
  intro hash
  obtain ⟨t,ys,c,o,⟨bt,_⟩,bound,price,path⟩ := batchLive code pc h hash
  exact ⟨t,ys,c,o,bt,bound,price,path.fixed⟩

#print axioms Reports.ask
#print axioms LiveReports.endAt
#print axioms LiveReports.before
#print axioms begin_walk
#print axioms batchLive
#print axioms batch
end Alias29.U2752.HT3.FixedBatch
