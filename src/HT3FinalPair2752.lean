import HT3LoopFull2752
import HT3FinalRoot2752
import HT3RootKeygen2752

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000
namespace Alias29.U2752.HT3.Last
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
section
open TopBatch (Items)
open TopCombine (loc)
open Loop (Layout Live Post price)
variable {im : Image} {b : Word} {s t : MachineState} {g : Loop.Layout}
variable {p m n i j k w fuel limit : Nat} {xs ys : Items}
variable {P Q : MachineState → Items → ExecCost → Prop}

def Reports (im : Image) (s : MachineState) (limit : Nat)
    (P : MachineState → Items → ExecCost → Prop) :=
  ∃ eval : OracleComp HashSpec (MachineState × Items),
    SimRun im s eval limit (fun t a c => t = a.1 ∧ P t a.2 c)

theorem Reports.endAt (st : Steps im s k w t) (le : k ≤ limit)
    (out : P t xs ⟨k,w,0,0⟩) : Reports im s limit P := by
  refine ⟨_,(SimRun.of_steps_val (t,xs) st).conseq le ?_⟩
  rintro _ _ _ ⟨rfl,rfl,rfl⟩ _; exact ⟨rfl,out⟩

theorem Reports.before {bound : Nat} (st : Steps im s k w t) (tail : Reports im t limit P)
    (le : k+limit ≤ bound) (out : ∀ u xs c, P u xs c → Q u xs ((ExecCost.mk k w 0 0).add c)) :
    Reports im s bound Q := by
  obtain ⟨eval,sim⟩ := tail
  refine ⟨_,(SimRun.steps_then st sim).conseq le ?_⟩
  rintro u a _ ⟨c,⟨eq,post⟩,_,rfl⟩ _; exact ⟨eq,out u a.2 c post⟩

theorem Reports.ask {bound : Nat} (call : TopHash.Call im s t 13 (TopHash.pairWords s))
    (le : 14+limit ≤ bound)
    (tail : ∀ a, Reports im (writeHash t a) limit
      (fun u xs c => P u xs ((ExecCost.mk 14 143 1 1).add c))) :
    Reports im s bound P := by
  unfold Reports at tail; choose next cont using tail
  have chain := SimRun.bind (ideal₂ := next) (m₂ := limit)
    (P₂ := fun _ _ c u result d => u = result.1 ∧ P u result.2 (c.add d)) call.sim
    (by rintro _ a _ ⟨rfl,rfl⟩ _; exact cont a)
  refine ⟨_,chain.conseq le ?_⟩
  rintro _ _ _ ⟨_,_,_,_,_,_,post,_,rfl⟩ _; exact post

abbrev Walk (im : Image) (b : Word) (g : Loop.Layout) (p m n fuel : Nat)
    (s : MachineState) (xs : Items) :=
  Reports im s (price g fuel (g.cap-xs.length)) (Post im b g p m n fuel s xs)

theorem filter (code : Matched.Blocks im b) (pc : s.pc = loc b 351)
    (v : TopBatch.Next.Ready g s xs) (fields : Loop.Fields g p m n s) (fuel : Nat) :
    Walk im b g p m n fuel s xs := by
  obtain ⟨t,run,hle,_,post⟩ := Loop.finish_post code pc v fields fuel
  exact Reports.endAt (xs := xs) run hle post

theorem turn (pc : s.pc = loc b 324) (v : Live g p m n s xs i j)
    (run : Steps im s k k t) (le : k ≤ 7*g.r+16) (act : TopBatch.Next.Action g s xs i j ys k)
    (regs : RegsPreserved TopBatch.Next.clob s t) (frame : Loop.Keep g s t)
    (cont : Walk im b g p m n fuel t ys) : Walk im b g p m n (fuel+1) s xs :=
  Reports.before run cont (Loop.turn_price_le le act) fun _ _ _ out =>
    out.of_turn pc v run le act regs frame
end
section
open TopBatch (Items completed)
open TopBatch.Next (turns)
open TopCombine (loc)
open Loop (Layout Bounds Live setup comparisons)
variable {im : Image} {b : Word} {s : MachineState} {g : Loop.Layout}
variable {p m n i j fuel : Nat} {xs : Items}

theorem request (code : Matched.Blocks im b) (pc : s.pc = loc b 240) (pair : TopHash.PairReady s)
    (h : Bounds g p m) (v : Live g p m n s xs i j)
    (cont : ∀ (u : MachineState) (ys : Items), u.pc = loc b 324 → Live g p m (n+1) u ys i j →
      Walk im b g p m (n+1) fuel u ys) :
    Walk im b g p m n fuel s xs := by
  have here : s.pc = loc b 206 + 136 := by rw [pc,loc,loc,BitVec.add_assoc]; rfl
  have call := pair.call code.hash here
  refine Reports.ask call (Loop.insert_price_le v) fun a => ?_
  obtain ⟨u,k,st,le,saved,cost⟩ := Loop.reply code pc pair h v a
  obtain ⟨frame,ready,fields,limit,result⟩ := Loop.updated h v saved
  have after : Walk im b g p m (n+1) fuel u (Loop.refresh u xs (g.a+32*n)) := by
    rcases result with ⟨next,cur⟩ | ⟨next,_⟩
    · exact cont _ _ next ⟨cur,fields,limit⟩
    · exact filter code next ready fields fuel
  exact Reports.before st after (by rw [Loop.refresh_length]; exact Nat.add_le_add_right le _)
    fun _ _ _ out => out.of_insert pc v pair call frame st le saved cost

theorem walk (code : Matched.Blocks im b) (pc : s.pc = loc b 324)
    (h : Bounds g p m) (v : Live g p m n s xs i j) (le : turns g i j ≤ fuel) :
    Walk im b g p m n fuel s xs := by
  induction fuel generalizing s xs n i j with
  | zero => have := v.cur.col; unfold turns at le; omega
  | succ fuel ih =>
    obtain ⟨u,ys,k,st,bound,action,regs,frame,dest⟩ := Loop.step code pc h v
    refine turn pc v st bound action regs frame ?_
    cases dest with
    | again here live count drop => exact ih here live (by omega)
    | done here ready fields => exact filter code here ready fields fuel
    | request here pair live right _ =>
      have := TopBatch.Next.next_col (i := i) right
      exact request code here pair h live (fun _ _ next cur => ih next cur (by omega))

theorem begin_walk (code : Matched.Blocks im b) (pc : s.pc = loc b 300) (h : Loop.Input g p m s) :
    ∃ t, Steps im s (setup g) (setup g) t ∧ RegsPreserved TopCombine.scratch s t ∧
      t.mem = (completed s g.f).mem ∧ Walk im b g p m g.r (comparisons g) t [] := by
  obtain ⟨t,st,regs,mem,hstep⟩ := h.setup_step code pc
  refine ⟨t,st,regs,mem,?_⟩
  rcases hstep with ⟨next,first,turns0⟩ | ⟨next,buf,flds⟩
  · exact walk code next h.toBounds first turns0.le
  · exact filter code next buf flds _

theorem batch (code : Matched.Blocks im b) (pc : s.pc = loc b 300) (h : Loop.Input g p m s) :
    Reports im s (Loop.budget g g.cap) (Loop.Batch im b g p m s) := by
  obtain ⟨u,st,regs,mem,sim⟩ := begin_walk code pc h
  exact Reports.before st sim le_rfl fun _ _ _ out => out.toBatch h st regs mem
end
section
open TopBatch (Items prepared survivors)
open TopCombine (loc First NoRows)
open Keygen.RootPackets (Pair Nodes)
open Loop (Layout)
variable {im : Image} {b ra : Word} {s t : MachineState} {g : Loop.Layout}
variable {m n l d : Nat} {ys : Items} {c : ExecCost} {x : Option Pair}

def Pick (s : MachineState) (l n : Nat) (x : Option Pair) :=
  (NoRows (prepared s) l n ∧ x = none) ∨
  ∃ i j, First (prepared s) l n i j ∧ x = some (TopCall.pair (Root.chosen s i j))

theorem pick (s : MachineState) (l n : Nat) : ∃ x, Pick s l n x := by
  rcases TopCombine.choose (prepared s) l n with none|⟨i,j,first⟩
  · exact ⟨_,.inl ⟨none,rfl⟩⟩
  · exact ⟨_,.inr ⟨i,j,first,rfl⟩⟩

def rootCost (cap n : Nat) := (8*n+6)*cap + 15
def limit (g : Loop.Layout) (n : Nat) := Loop.budget g g.cap + rootCost g.cap n

theorem terminal (code : Matched.Blocks im b) (ret : TopCall.Code im b)
    (h : Ready s b ra l n) (sel : Pick s l n x) :
    ∃ t k, Steps im s k k t ∧ k ≤ rootCost l n ∧
      Root.Returned s t ra (if x.isSome then 1 else 0) (x.getD (0,0)) := by
  rcases sel with ⟨none,rfl⟩|⟨i,j,hit,rfl⟩
  · obtain ⟨t,run,out⟩ := Root.miss code.batch ret h.toReady none
    exact ⟨t,_,run,by unfold Root.missCost rootCost; omega,out⟩
  · obtain ⟨t,run,out⟩ := Root.accept code.batch ret h.toReady hit (h.aligned i j hit)
    exact ⟨t,_,run,Root.success_le hit,out.toReturned⟩

structure Exit (im : Image) (b ra : Word) (g : Loop.Layout) (m n : Nat) (s t : MachineState)
    (x : Option Pair) (c : ExecCost) : Prop where
  pc : t.pc = ra &&& ~~~1#64
  status : t.getReg .x10 = if x.isSome then 1 else 0
  nodes : Nodes t (x.getD (0,0))
  blocks : c.blocks ≤ g.cap
  calls : c.calls = c.blocks
  price : c.cycles = c.steps+147*c.blocks
  path : ∃ u ys a k, Loop.Batch im b g 0x92040 m s u ys a ∧
    Pick u (survivors ys).length n x ∧ Steps im u k k t ∧
    Root.Returned u t ra (if x.isSome then 1 else 0) (x.getD (0,0)) ∧
    c = a.add ⟨k,k,0,0⟩

theorem reach (code : Matched.Blocks im b) (ret : TopCall.Code im b) (pc : s.pc = loc b 300)
    (h : Loop.Input g 0x92040 m s) (ctx : Context s g ra d n) :
    ∃ tree : OracleComp HashSpec (Option Pair),
      SimRun im s tree (limit g n) (Exit im b ra g m n s) := by
  obtain ⟨eval,sim⟩ := batch code pc h
  choose select spec using pick
  let f : MachineState × Items → Option Pair :=
    fun a => select a.1 (survivors a.2).length n
  refine ⟨_,SimRun.then_steps_var (M := rootCost g.cap n) (SimRun.map f sim) ?_⟩
  rintro u _ a ⟨⟨v,ys⟩,⟨eq,out⟩,rfl⟩ _
  change u = v at eq
  subst v
  change Loop.Batch im b g 0x92040 m s u ys a at out
  have sel := spec u (survivors ys).length n
  obtain ⟨t,k,run,le,last⟩ := terminal code ret (ready h ctx out) sel
  have count := (TopBatch.survivors_length ys).trans out.size
  have bound := Nat.mul_le_mul_left (8*n+6) count
  have cy := out.cycles
  refine ⟨k,k,t,?_,run,last.pc,last.flag,last.limbs,?_,?_,?_,u,ys,a,k,out,sel,run,last,rfl⟩
  · unfold rootCost at le ⊢; omega
  · exact out.blocks
  · exact out.calls
  · simp only [ExecCost.add]; omega

theorem signer (pc : s.pc = 0x5cb8) (h : Loop.Input g 0x92040 m s)
    (ctx : Context s g 0x1010 d n) :
    ∃ tree : OracleComp HashSpec (Option Pair),
      SimRun Signer.image s tree (limit g n) (Exit Signer.image 0x5808 0x1010 g m n s) :=
  reach Matched.signer TopCall.signer pc h ctx
end
#print axioms terminal
#print axioms reach
#print axioms signer
end Alias29.U2752.HT3.Last
