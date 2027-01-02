import HT3LoopRefresh2752
import HT3LoopMeta2752
namespace Alias29.U2752.HT3.Loop
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items)
open TopCombine (loc)
open TopHash
set_option maxRecDepth 7000
set_option maxHeartbeats 1300000

variable {im : Image} {b : Word} {s : MachineState} {g : Layout}
variable {p m n i j : Nat} {xs : Items}

theorem reply (c : Matched.Blocks im b) (pc : s.pc = loc b 240) (pair : PairReady s)
    (h : Bounds g p m) (v : Live g p m n s xs i j) (a : BitVec 256) :
    ∃ t k, Steps im (writeHash (pairState s (loc b 206)) a) k (k+18) t ∧
      k ≤ 7*(g.r+g.cap)+44 ∧ Matched.Appended b s t a n m ∧
      ∃ z ≤ 7*n+8, k = 29+z+Matched.writeCost s := by
  have here : s.pc = loc b 206 + 136 := by rw [pc,loc,loc,BitVec.add_assoc]; rfl
  obtain ⟨table,_,_⟩ := v.table h
  obtain ⟨parse,atStore,parsed⟩ := pair.reply c.hash here a
  obtain ⟨space,pos,md⟩ := table.space.move parsed.toFrame
  have stores := space.steps c.hash atStore
  let r := stored (pairResult s (loc b 206) a) (loc b 206)
  have f : Matched.Fresh s r a n m :=
    Matched.fresh table ⟨_,parsed,pos,parsed.entry space table.fit (md.trans table.modEq) _⟩
  have scan : r.pc = loc b 283 := by
    change loc b 206 + 308 = _
    rw [loc,loc,BitVec.add_assoc]; rfl
  obtain ⟨u,z,twins,le,done⟩ := f.layout.run c.twins scan
  have out := Matched.insert table f done
  obtain ⟨used,stop⟩ := out.cursors table
  have frame := out.regs .x4 (by decide)
  have more : TopCombine.moreSpace u = TopCombine.moreSpace s := by
    rw [TopCombine.moreSpace,used,stop]; rfl
  have room := v.cur.writable
  have valid : TopCombine.Room u :=
    ⟨by rw [frame]; exact room.frame,by rw [used]; exact room.out,
      by rw [frame,used]; exact room.separate⟩
  have use : u.pc = loc b 342 := by rw [out.pc,v.cur.ready.ctl.mode,Matched.destination]; rfl
  obtain ⟨t,st,next,regs,save,x9,x8⟩ := TopCombine.reuse c.batch.combine use valid
  rw [more] at st next
  rw [out.record] at save
  have ptr := save.ptr
  have cur := save.cursor
  rw [used] at ptr x9
  rw [frame,used] at cur
  rw [stop] at x8
  have bound : Matched.writeCost s ≤ 7 := by unfold Matched.writeCost; split <;> decide
  have := v.cur.room
  have := v.limit
  refine ⟨t,29+z+Matched.writeCost s,?_,by omega,
    ⟨next,out.regs.trans regs (fun _ e => e) (by decide),
      x9,x8,ptr,cur,u,out,regs,save⟩,z,le,rfl⟩
  exact (((parse.trans stores).trans twins).trans st).of_eq rfl
    (by change 14+33+z+Matched.writeCost s = _; omega)
end
section
set_option maxRecDepth 7000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopCombine (loc)
section
open TopBatch (Items w small)
open TopBatch.Next (Ready Cursor turns clob)
variable {im : Image} {b : Word} {s t : MachineState} {g : Layout}
variable {p m n i j : Nat} {xs : Items}

def SameLabels (t : MachineState) : Prop :=
  TopCombine.read t (t.getReg .x17 + 24) = TopCombine.read t (t.getReg .x18 + 24)

inductive Branch (b : Word) (g : Layout) (p m n : Nat) (xs : Items) (i j : Nat)
    (t : MachineState) : Items → Prop where
  | again {ys : Items} {i' j' : Nat} (here : t.pc = loc b 324)
      (live : Live g p m n t ys i' j') (count : xs.length ≤ ys.length)
      (drop : turns g i' j' + 1 = turns g i j) : Branch b g p m n xs i j t ys
  | done {ys : Items} (here : t.pc = loc b 351) (ready : Ready g t ys)
      (fields : Fields g p m n t) :
      Branch b g p m n xs i j t ys
  | request (here : t.pc = loc b 240) (pair : TopHash.PairReady t)
      (live : Live g p m n t xs i (j+1)) (right : j < g.n) (tags : SameLabels t) :
      Branch b g p m n xs i j t xs

theorem step (c : Matched.Blocks im b) (pc : s.pc = loc b 324)
    (h : Bounds g p m) (v : Live g p m n s xs i j) :
    ∃ t ys k, Steps im s k k t ∧ k ≤ 7*g.r+16 ∧ TopBatch.Next.Action g s xs i j ys k ∧
      RegsPreserved clob s t ∧ Keep g s t ∧ Branch b g p m n xs i j t ys := by
  by_cases hit : j < g.n ∧ TopCombine.label s .x29 = TopCombine.label s .x31
  · obtain ⟨live,eq⟩ := hit
    obtain ⟨z,cmp,atNext,regs,mem,left,right,here⟩ := TopBatch.Next.compare_one c.batch pc v.cur live
    rw [if_neg (by rw [eq]; simp)] at here
    obtain ⟨u,openOld,lookup,st,start,last⟩ := TopCombine.old_start c.batch.combine here
      atNext.ready.ctl.ne atNext.ready.ctl.frameSpan
    rw [atNext.ready.ctl.frame,show w g.f + 0 = w g.f from BitVec.add_zero _,
      TopBatch.word_read,atNext.ready.data.start] at start
    rw [atNext.ready.ctl.frame,show w g.f + 44 = w (g.f+44) from bv_ofNat_add _ _,
      TopBatch.word_read,atNext.ready.data.complete] at last
    have query : TopBatch.Next.Query g s u i j :=
      ⟨st.mem.trans mem,eq,st.ptrL.trans left,st.ptrR.trans right,start,last⟩
    have cur := atNext.advance st.kept st.mem
    have slots := g.slots.2
    have bound := g.array.2
    have valid : TopCombine.span (u.getReg .x8) (32*g.r) := by
      rw [start,TopCombine.span,small (by omega),MEMORY_BYTES]
      exact ⟨g.slots.1,by omega⟩
    have lim : (u.getReg .x9).toNat = (u.getReg .x8).toNat + 32*g.r := by
      rw [last,start,small (by omega),small (by omega)]
    obtain ⟨t,k,run,upper,fixed,result⟩ :=
      TopCombine.oldPairs c.batch.combine lookup g.r valid lim cur.writable
    have all := (cmp.trans openOld).trans run
    have kept : RegsPreserved clob s t :=
      (regs.trans st.kept (c := clob) (fun _ e => e) (by decide)).trans fixed
        (fun _ e => e) (by decide)
    rcases result with ⟨none,count,exit,same⟩ | ⟨l,lt,prev,ok,count,exit,save,_,_⟩
    · subst k
      have frame : TopBatch.Next.Frame g s t := .same (same.trans query.mem)
      have state : Live g p m n t xs i (j+1) :=
        ⟨cur.advance fixed same,v.fields.walk h kept frame,v.limit⟩
      have pair : TopHash.PairReady t :=
        ⟨state.fields.ports,state.cur.ready.ctl.ne,(state.table h).1.space.nodeFrame,
          by rw [fixed .x17 (by decide),query.left]; exact v.fields.left i v.cur.row,
          by rw [fixed .x18 (by decide),query.right]; exact v.fields.right j live⟩
      have tags : SameLabels t := by
        have equal := query.equal
        simp only [TopCombine.label,TopCombine.pointed,v.cur.left,v.cur.right,BitVec.add_zero,
          TopBatch.word_read s (g.row i),TopBatch.word_read s (g.col j)] at equal
        have memEq : t.mem = s.mem := same.trans query.mem
        have reread (p : Word) : TopCombine.read t p = TopCombine.read s p := by
          simp only [TopCombine.read,MachineState.getWord32,MachineState.getMem,memEq]
        rw [SameLabels,fixed .x17 (by decide),fixed .x18 (by decide),query.left,query.right]
        simpa only [reread] using equal
      exact ⟨t,xs,_,all,by omega,.issue live query none,kept,ordinary frame,
        .request exit pair state live tags⟩
    · subst k
      have ready := TopBatch.Next.appended cur start lt fixed save
      have frame : TopBatch.Next.Frame g s t :=
        (TopBatch.Next.Frame.same query.mem).trans (TopBatch.Next.saved_frame cur save)
      refine ⟨t,_,_,all,by omega,.reuse live query lt prev ok,kept,ordinary frame,?_⟩
      split at exit
      · rename_i avail
        have le : xs.length ≤ (TopBatch.Next.extend g u xs l).length := by simp
        have state : Cursor g t (TopBatch.Next.extend g u xs l) i (j+1) :=
          ⟨ready,by rw [TopBatch.Next.extend_length]; exact cur.remaining.mp avail,cur.row,cur.col,
            (fixed _ (by decide)).trans cur.left,(fixed _ (by decide)).trans cur.right⟩
        exact .again exit ⟨state,v.fields.walk h kept frame,
          v.limit.trans (Nat.add_le_add_left le _)⟩ le (TopBatch.Next.next_col live)
      · exact .done exit ready (v.fields.walk h kept frame)
  · obtain ⟨t,ys,k,run,cost,turn⟩ := TopBatch.Next.step c.batch pc v.cur
    refine ⟨t,ys,k,run,cost,turn.effect,turn.regs,ordinary turn.frame,?_⟩
    cases turn.dest with
    | filter here => exact .done here turn.ready (v.fields.walk h turn.regs turn.frame)
    | matched _ live fresh _ _ =>
      obtain ⟨_,query,_⟩ := fresh
      exact False.elim (hit ⟨live,query.equal⟩)
    | again here cur drop =>
      have le := turn.effect.extendsList.length_le
      exact .again here ⟨cur,v.fields.walk h turn.regs turn.frame,
        v.limit.trans (Nat.add_le_add_left le _)⟩ le drop
end
section
open TopBatch (Items w read survivors filterCost)
open TopBatch.Next (Ready Action)
variable {im : Image} {b : Word} {s t u : MachineState} {g : Layout}
variable {p m n i j k fuel : Nat} {xs ys zs : Items} {c : ExecCost}

def price (g : Layout) (fuel fresh : Nat) :=
  (7*g.r+16)*fuel + (7*(g.r+g.cap)+58)*fresh + (8*g.cap+10)

inductive History (im : Image) (b : Word) (g : Layout) (p m : Nat) :
    Nat → MachineState → Items → MachineState → Items → ExecCost → Prop where
  | finish {n : Nat} {s t : MachineState} {xs : Items}
      (pc : s.pc = loc b 351) (ready : Ready g s xs) (fields : Fields g p m n s)
      (run : Steps im s (filterCost s g.f xs) (filterCost s g.f xs) t)
      (exit : TopBatch.Filtered (loc b 300) s t g.f g.d xs) :
      History im b g p m n s xs t xs ⟨filterCost s g.f xs,filterCost s g.f xs,0,0⟩
  | turn {n i j k : Nat} {s u t : MachineState} {xs ys zs : Items} {c : ExecCost}
      (pc : s.pc = loc b 324) (live : Live g p m n s xs i j) (run : Steps im s k k u)
      (action : Action g s xs i j ys k) (rest : History im b g p m n u ys t zs c) :
      History im b g p m n s xs t zs ((ExecCost.mk k k 0 0).add c)
  | insert {n i j k : Nat} {s u t : MachineState} {xs ys : Items} {c : ExecCost}
      (pc : s.pc = loc b 240) (live : Live g p m n s xs i j) (pair : TopHash.PairReady s)
      (call : TopHash.Call im s (TopHash.pairState s (loc b 206)) 13 (TopHash.pairWords s))
      (a : BitVec 256) (reply : Steps im (writeHash (TopHash.pairState s (loc b 206)) a) k (k+18) u)
      (saved : Matched.Appended b s u a n m)
      (cost : ∃ z ≤ 7*n+8, k = 29+z+Matched.writeCost s)
      (rest : History im b g p m (n+1) u (refresh u xs (g.a+32*n)) t ys c) :
      History im b g p m n s xs t ys
        ((ExecCost.mk 14 143 1 1).add ((ExecCost.mk k (k+18) 0 0).add c))

structure Result (b : Word) (g : Layout) (n : Nat) (t : MachineState) (ys : Items)
    (c : ExecCost) : Prop where
  pc : t.pc = (if w (g.f-64) = t.getReg .x6 then loc b 318 else TopBatch.seek (loc b 300))
  cursor : t.getReg .x4 = w (g.f-64)
  mode : t.getReg .x7 = (if w (g.f-64) = t.getReg .x6 then 2 else 1)
  used : read t (g.f+52) = g.d+4*(survivors ys).length
  output : TopBatch.Output t g.d (survivors ys)
  size : ys.length ≤ g.cap
  endEq : read t (g.f+4) = g.a+32*(n+c.blocks)
  cycles : c.cycles = c.steps+147*c.blocks
  calls : c.calls = c.blocks

structure Post (im : Image) (b : Word) (g : Layout) (p m n fuel : Nat)
    (s : MachineState) (xs : Items) (t : MachineState) (ys : Items) (c : ExecCost) : Prop
    extends Result b g n t ys c where
  regs : RegsPreserved changed s t
  frame : Keep g s t
  blocks : c.blocks ≤ g.cap-xs.length
  bound : c.steps ≤ price g fuel c.blocks
  trace : History im b g p m n s xs t ys c

def Travel (im : Image) (b : Word) (g : Layout) (p m n fuel : Nat)
    (s : MachineState) (xs : Items) : Prop :=
  ∃ ideal : OracleComp HashSpec Items,
    SimRun im s ideal (price g fuel (g.cap-xs.length)) (Post im b g p m n fuel s xs)

theorem finish_post (code : Matched.Blocks im b) (pc : s.pc = loc b 351)
    (v : Ready g s xs) (fields : Fields g p m n s) (fuel : Nat) :
    ∃ t, Steps im s (filterCost s g.f xs) (filterCost s g.f xs) t ∧
      filterCost s g.f xs ≤ price g fuel (g.cap - xs.length) ∧
      TopBatch.Filtered (loc b 300) s t g.f g.d xs ∧
      Post im b g p m n fuel s xs t xs ⟨filterCost s g.f xs,filterCost s g.f xs,0,0⟩ := by
  obtain ⟨t,run,le,done,_,frame⟩ := TopBatch.Next.finish code.batch v pc
  have x6 := done.regs .x6 (by decide)
  have keep : RegsPreserved changed s t :=
    fun q ne => done.regs q (fun e => ne
      ((by decide : ∀ r ∈ [Reg.x4,.x7,.x8,.x9,.x13,.x14,.x15],r ∈ changed) _ e))
  refine ⟨t,run,by unfold price; omega,done,
    ⟨⟨by rw [done.pc,x6,TopBatch.combinePC],done.cursor,
      by rw [done.mode,v.ctl.mode,x6],done.used,done.data,v.size,?_,rfl,rfl⟩,
    keep,ordinary frame,Nat.zero_le _,by change filterCost s g.f xs ≤ price g fuel 0; unfold price; omega,
    .finish pc v fields run done⟩⟩
  have := g.frame.2.1; have := g.frame.2.2; have := g.children.2; have := g.slots.2; have := g.array.2
  exact (frame _ ⟨by omega,by omega⟩ (by omega) (by omega)).trans fields.endEq

theorem turn_price_le (le : k ≤ 7*g.r+16) (act : Action g s xs i j ys k) :
    k + price g fuel (g.cap - ys.length) ≤ price g (fuel+1) (g.cap - xs.length) := by
  have size := act.extendsList.length_le
  have mono := Nat.mul_le_mul_left (7*(g.r+g.cap)+58)
    (show g.cap-ys.length ≤ g.cap-xs.length by omega)
  unfold price; rw [Nat.mul_succ]; omega

theorem Post.of_turn (pc : s.pc = loc b 324) (v : Live g p m n s xs i j)
    (run : Steps im s k k u) (le : k ≤ 7*g.r+16) (act : Action g s xs i j ys k)
    (regs : RegsPreserved TopBatch.Next.clob s u) (frame : Keep g s u)
    (out : Post im b g p m n fuel u ys t zs c) :
    Post im b g p m n (fuel+1) s xs t zs ((ExecCost.mk k k 0 0).add c) := by
  have size := act.extendsList.length_le
  have cy := out.cycles; have limit := out.blocks; have bound := out.bound
  refine ⟨⟨out.pc,out.cursor,out.mode,out.used,out.output,out.size,
    by simpa only [ExecCost.add,Nat.zero_add] using out.endEq,
    by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add]; rw [out.calls]⟩,
    regs.trans out.regs (by decide) (fun _ e => e),frame.trans out.frame,
    by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add,Nat.zero_add]; unfold price at bound ⊢; rw [Nat.mul_succ]; omega,
    .turn pc v run act out.trace⟩

theorem finish (code : Matched.Blocks im b) (pc : s.pc = loc b 351)
    (v : Ready g s xs) (fields : Fields g p m n s) (fuel : Nat) :
    Travel im b g p m n fuel s xs := by
  obtain ⟨t,run,hle,_,post⟩ := finish_post code pc v fields fuel
  refine ⟨_,(SimRun.of_steps_val xs run).conseq hle ?_⟩
  rintro _ _ _ ⟨rfl,rfl,rfl⟩ _; exact post

theorem advance (pc : s.pc = loc b 324) (v : Live g p m n s xs i j)
    (run : Steps im s k k u) (le : k ≤ 7*g.r+16) (action : Action g s xs i j ys k)
    (regs : RegsPreserved TopBatch.Next.clob s u) (frame : Keep g s u)
    (cont : Travel im b g p m n fuel u ys) : Travel im b g p m n (fuel+1) s xs := by
  obtain ⟨ideal,sim⟩ := cont
  refine ⟨ideal,(SimRun.steps_then run sim).conseq (turn_price_le le action) ?_⟩
  rintro t zs _ ⟨c,out,_,rfl⟩ _
  exact out.of_turn pc v run le action regs frame
end
end
end Alias29.U2752.HT3.Loop
