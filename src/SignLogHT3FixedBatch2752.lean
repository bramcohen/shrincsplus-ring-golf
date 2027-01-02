import SignLogLiveSegment2752
import HT3LoopFull2752

namespace Alias29.U2752.HT3.FixedBatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items w completed filterCost)
open TopBatch.Next (Ready Action turns)
open TopCombine (loc)
open Loop (Layout Bounds Live Fields refresh Post price setup comparisons)
set_option maxRecDepth 7000
set_option maxHeartbeats 1600000

variable {im : Image} {b : Word} {s t : MachineState} {g : Loop.Layout}
variable {p m n i j k w fuel limit : Nat} {xs ys : Items}
variable {P Q : MachineState → Items → ExecCost → Prop}

def Reports (im : Image) (s : MachineState) (limit : Nat)
    (P : MachineState → Items → ExecCost → Prop) :=
  ∀ h : Hash, ∃ t xs c o, P t xs c ∧ c.steps ≤ limit ∧
    c.cycles = o + 130*c.blocks ∧ FixedSegment im h (Eq t) s c.blocks o

theorem Reports.endAt (st : Steps im s k w t) (le : k ≤ limit)
    (out : P t xs ⟨k,w,0,0⟩) : Reports im s limit P :=
  fun _ => ⟨t,xs,_,w,out,le,rfl,.steps st (.next rfl)⟩

theorem Reports.before {bound : Nat} (st : Steps im s k w t) (tail : Reports im t limit P)
    (le : k+limit ≤ bound) (out : ∀ u xs c, P u xs c → Q u xs ((ExecCost.mk k w 0 0).add c)) :
    Reports im s bound Q := by
  intro h; obtain ⟨u,zs,c,o,post,steps,price,path⟩ := tail h
  exact ⟨u,zs,_,w+o,out _ _ _ post,(Nat.add_le_add_left steps k).trans le,
    by simp only [ExecCost.add,Nat.zero_add,price,Nat.add_assoc],
    by simpa only [ExecCost.add,Nat.zero_add] using FixedSegment.steps st path⟩

theorem Reports.ask {bound : Nat} (call : TopHash.Call im s t 13 (TopHash.pairWords s))
    (le : 14+limit ≤ bound)
    (tail : ∀ a, Reports im (writeHash t a) limit
      (fun u xs c => P u xs ((ExecCost.mk 14 143 1 1).add c))) :
    Reports im s bound P := by
  intro h; obtain ⟨u,zs,c,o,post,steps,price,path⟩ := tail (h (hashInput t)) h
  refine ⟨u,zs,_,13+o,post,(Nat.add_le_add_left steps 14).trans le,
    by simp only [ExecCost.add]; omega,?_⟩
  have blocks : (hashInput t).blocks = 1 := by rw [call.input]; rfl
  change FixedSegment im h (Eq u) s (1+c.blocks) (13+o)
  rw [← blocks]; exact .steps call.prep (.hash call.op call.ports.mode call.valid path)

inductive Exact (oracle : Hash) (im : Image) (b : Word) (g : Layout) (p m : Nat) :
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

def Actual (oracle : Hash) (im : Image) (b : Word) (g : Layout) (p m : Nat)
    (s t : MachineState) (ys : Items) (c : ExecCost) : Prop :=
  ∃ u d, Steps im s (Loop.setup g) (Loop.setup g) u ∧
    Exact oracle im b g p m g.r u [] t ys d ∧ c = (ExecCost.mk (Loop.setup g) (Loop.setup g) 0 0).add d

variable {oracle : Hash}

def LiveReports (oracle : Hash) (im : Image) (s : MachineState) (limit : Nat)
    (P : MachineState → Items → ExecCost → Prop) :=
  ∃ t xs c o, P t xs c ∧ c.steps ≤ limit ∧
    c.cycles = o + 130*c.blocks ∧ LiveSegment im oracle (Eq t) s c.blocks o

theorem LiveReports.endAt (st : Steps im s k w t) (le : k ≤ limit)
    (out : P t xs ⟨k,w,0,0⟩) : LiveReports oracle im s limit P :=
  ⟨t,xs,_,w,out,le,rfl,.steps st (.next rfl)⟩

theorem LiveReports.before {bound : Nat} (st : Steps im s k w t) (tail : LiveReports oracle im t limit P)
    (le : k+limit ≤ bound) (out : ∀ u xs c, P u xs c → Q u xs ((ExecCost.mk k w 0 0).add c)) :
    LiveReports oracle im s bound Q := by
  obtain ⟨u,zs,c,o,post,steps,price,path⟩ := tail
  exact ⟨u,zs,_,w+o,out _ _ _ post,(Nat.add_le_add_left steps k).trans le,
    by simp only [ExecCost.add,Nat.zero_add,price,Nat.add_assoc],
    by simpa only [ExecCost.add,Nat.zero_add] using LiveSegment.steps st path⟩

theorem LiveReports.ask {bound : Nat} (call : TopHash.Call im s t 13 (TopHash.pairWords s))
    (le : 14+limit ≤ bound)
    (tail : ∀ a, a = oracle (TopHash.packet (TopHash.pairWords s)) → LiveReports oracle im (writeHash t a) limit
      (fun u xs c => P u xs ((ExecCost.mk 14 143 1 1).add c))) :
    LiveReports oracle im s bound P := by
  obtain ⟨u,zs,c,o,post,steps,price,path⟩ := tail _ (congrArg oracle call.input)
  refine ⟨u,zs,_,13+o,post,(Nat.add_le_add_left steps 14).trans le,
    by simp only [ExecCost.add]; omega,?_⟩
  have blocks : (hashInput t).blocks = 1 := by rw [call.input]; rfl
  change LiveSegment im oracle (Eq u) s (1+c.blocks) (13+o)
  rw [← blocks]; exact .steps call.prep (.hash call.op call.ports.mode call.valid path)

abbrev Walk (oracle : Hash) (im : Image) (b : Word) (g : Loop.Layout) (p m n fuel : Nat)
    (s : MachineState) (xs : Items) :=
  LiveReports oracle im s (price g fuel (g.cap-xs.length)) (fun t ys c =>
    Post im b g p m n fuel s xs t ys c ∧ Exact oracle im b g p m n s xs t ys c)

theorem filter (code : Matched.Blocks im b) (pc : s.pc = loc b 351)
    (v : Ready g s xs) (fields : Fields g p m n s) (fuel : Nat) :
    Walk oracle im b g p m n fuel s xs := by
  obtain ⟨t,run,hle,done,post⟩ := Loop.finish_post code pc v fields fuel
  exact LiveReports.endAt (xs := xs) run hle ⟨post,.finish pc v fields run done⟩

theorem turn (pc : s.pc = loc b 324) (v : Live g p m n s xs i j)
    (run : Steps im s k k t) (le : k ≤ 7*g.r+16) (act : Action g s xs i j ys k)
    (regs : RegsPreserved TopBatch.Next.clob s t) (frame : Loop.Keep g s t)
    (cont : Walk oracle im b g p m n fuel t ys) : Walk oracle im b g p m n (fuel+1) s xs :=
  LiveReports.before run cont (Loop.turn_price_le le act) fun _ _ _ ⟨out,tr⟩ =>
    ⟨out.of_turn pc v run le act regs frame,.turn pc v run act tr⟩

theorem request (code : Matched.Blocks im b) (pc : s.pc = loc b 240) (pair : TopHash.PairReady s)
    (h : Bounds g p m) (v : Live g p m n s xs i j) (tags : Loop.SameLabels s)
    (cont : ∀ (u : MachineState) (ys : Items), u.pc = loc b 324 → Live g p m (n+1) u ys i j →
      Walk oracle im b g p m (n+1) fuel u ys) :
    Walk oracle im b g p m n fuel s xs := by
  have here : s.pc = loc b 206 + 136 := by rw [pc,loc,loc,BitVec.add_assoc]; rfl
  have call := pair.call code.hash here
  refine LiveReports.ask call (Loop.insert_price_le v) fun a actual => ?_
  obtain ⟨u,k,st,le,saved,cost⟩ := Loop.reply code pc pair h v a
  obtain ⟨frame,ready,fields,limit,result⟩ := Loop.updated h v saved
  have after : Walk oracle im b g p m (n+1) fuel u (Loop.refresh u xs (g.a+32*n)) := by
    rcases result with ⟨next,cur⟩ | ⟨next,_⟩
    · exact cont _ _ next ⟨cur,fields,limit⟩
    · exact filter code next ready fields fuel
  exact LiveReports.before st after (by rw [Loop.refresh_length]; exact Nat.add_le_add_right le _)
    fun _ _ _ ⟨out,tr⟩ =>
      ⟨out.of_insert pc v pair call frame st le saved cost,
       .insert pc v pair call a actual tags (frame.trans out.frame) st saved cost tr⟩

theorem walk (code : Matched.Blocks im b) (pc : s.pc = loc b 324)
    (h : Bounds g p m) (v : Live g p m n s xs i j) (le : turns g i j ≤ fuel) :
    Walk oracle im b g p m n fuel s xs := by
  induction fuel generalizing s xs n i j with
  | zero => have := v.cur.col; unfold turns at le; omega
  | succ fuel ih =>
    obtain ⟨u,ys,k,st,bound,action,regs,frame,dest⟩ := Loop.step code pc h v
    refine turn pc v st bound action regs frame ?_
    cases dest with
    | again here live count drop => exact ih here live (by omega)
    | done here ready fields => exact filter code here ready fields fuel
    | request here pair live right tags =>
      have := TopBatch.Next.next_col (i := i) right
      exact request code here pair h live tags (fun _ _ next cur => ih next cur (by omega))

theorem begin_walk (code : Matched.Blocks im b) (pc : s.pc = loc b 300) (h : Loop.Input g p m s) :
    ∃ t, Steps im s (setup g) (setup g) t ∧ RegsPreserved TopCombine.scratch s t ∧
      t.mem = (completed s g.f).mem ∧ Walk oracle im b g p m g.r (comparisons g) t [] := by
  obtain ⟨t,st,regs,mem,hstep⟩ := h.setup_step code pc
  refine ⟨t,st,regs,mem,?_⟩
  rcases hstep with ⟨next,first,turns0⟩ | ⟨next,buf,flds⟩
  · exact walk code next h.toBounds first turns0.le
  · exact filter code next buf flds _

theorem batchLive (code : Matched.Blocks im b) (pc : s.pc = loc b 300) (h : Loop.Input g p m s) :
    ∀ oracle : Hash, LiveReports oracle im s (Loop.budget g g.cap) (fun t ys c =>
      Loop.Batch im b g p m s t ys c ∧ Actual oracle im b g p m s t ys c) := by
  intro hash
  obtain ⟨u,st,regs,mem,sim⟩ := begin_walk (oracle := hash) code pc h
  exact LiveReports.before st sim le_rfl fun _ _ _ ⟨out,tr⟩ =>
    ⟨out.toBatch h st regs mem,u,_,st,tr,rfl⟩

theorem batch (code : Matched.Blocks im b) (pc : s.pc = loc b 300) (h : Loop.Input g p m s) :
    Reports im s (Loop.budget g g.cap) (Loop.Batch im b g p m s) := by
  intro hash
  obtain ⟨t,ys,c,o,⟨bt,_⟩,bound,price,path⟩ := batchLive code pc h hash
  exact ⟨t,ys,c,o,bt,bound,price,path.fixed⟩

#print axioms batchLive
#print axioms batch
end Alias29.U2752.HT3.FixedBatch
