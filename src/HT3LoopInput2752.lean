import HT3LoopCost2752

set_option maxRecDepth 7500
set_option maxHeartbeats 1600000
namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopCombine (loc)
section
open TopBatch (Items)
open TopBatch.Next (turns)
variable {im : Image} {b : Word} {s : MachineState} {g : Layout}
variable {p m n i j fuel : Nat} {xs : Items}

theorem insert_price_le (v : Live g p m n s xs i j) :
    14 + (7*(g.r+g.cap)+44 + price g fuel (g.cap-(xs.length+1))) ≤
      price g fuel (g.cap-xs.length) := by
  have := v.cur.room
  unfold price
  rw [show g.cap-xs.length = g.cap-(xs.length+1)+1 by omega,Nat.mul_succ]; omega

theorem Post.of_insert {u t : MachineState} {ys : Items} {k : Nat} {c : ExecCost} {a : BitVec 256}
    (pc : s.pc = loc b 240) (v : Live g p m n s xs i j) (pair : TopHash.PairReady s)
    (call : TopHash.Call im s (TopHash.pairState s (loc b 206)) 13 (TopHash.pairWords s))
    (frame : Keep g s u)
    (st : Steps im (writeHash (TopHash.pairState s (loc b 206)) a) k (k+18) u)
    (le : k ≤ 7*(g.r+g.cap)+44)
    (saved : Matched.Appended b s u a n m)
    (cost : ∃ z ≤ 7*n+8, k = 29+z+Matched.writeCost s)
    (out : Post im b g p m (n+1) fuel u (refresh u xs (g.a+32*n)) t ys c) :
    Post im b g p m n fuel s xs t ys
      ((ExecCost.mk 14 143 1 1).add ((ExecCost.mk k (k+18) 0 0).add c)) := by
  have room := v.cur.room
  have count := out.blocks; rw [refresh_length] at count
  have eq := out.endEq; have cy := out.cycles; have bound := out.bound
  refine ⟨⟨out.pc,out.cursor,out.mode,out.used,out.output,out.size,
    by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add]; rw [out.calls]⟩,
    saved.regs.trans out.regs (by decide) (fun _ e => e),frame.trans out.frame,
    by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add,Nat.zero_add]; unfold price at bound ⊢
       rw [Nat.add_comm 1 c.blocks,Nat.mul_succ]; omega,
    .insert pc v pair call a st saved cost out.trace⟩

theorem issue (code : Matched.Blocks im b) (pc : s.pc = loc b 240) (pair : TopHash.PairReady s)
    (h : Bounds g p m) (v : Live g p m n s xs i j)
    (cont : ∀ (u : MachineState) (ys : Items), u.pc = loc b 324 → Live g p m (n+1) u ys i j →
      Travel im b g p m (n+1) fuel u ys) :
    Travel im b g p m n fuel s xs := by
  have here : s.pc = loc b 206 + 136 := by rw [pc,loc,loc,BitVec.add_assoc]; rfl
  have call := pair.call code.hash here
  let budget := 7*(g.r+g.cap)+44 + price g fuel (g.cap-(xs.length+1))
  have tails (a : BitVec 256) :
      ∃ ideal : OracleComp HashSpec Items,
        SimRun im (writeHash (TopHash.pairState s (loc b 206)) a) ideal budget
          (fun t ys c => Post im b g p m n fuel s xs t ys ((ExecCost.mk 14 143 1 1).add c)) := by
    obtain ⟨u,k,st,le,saved,cost⟩ := reply code pc pair h v a
    obtain ⟨frame,ready,fields,limit,result⟩ := updated h v saved
    have after : Travel im b g p m (n+1) fuel u (refresh u xs (g.a+32*n)) := by
      rcases result with ⟨next,cur⟩ | ⟨next,_⟩
      · exact cont _ _ next ⟨cur,fields,limit⟩
      · exact finish code next ready fields fuel
    obtain ⟨ideal,sim⟩ := after
    refine ⟨ideal,(SimRun.steps_then st sim).conseq (by rw [refresh_length]; exact Nat.add_le_add_right le _) ?_⟩
    rintro t ys _ ⟨c,out,_,rfl⟩ _
    exact out.of_insert pc v pair call frame st le saved cost
  choose tail sims using tails
  have chain := SimRun.bind (ideal₂ := tail) (m₂ := budget)
    (P₂ := fun _ _ c t ys c' => Post im b g p m n fuel s xs t ys (c.add c')) call.sim
    (by rintro _ a _ ⟨rfl,rfl⟩ _; exact sims a)
  refine ⟨_,chain.conseq (insert_price_le v) ?_⟩
  rintro _ _ _ ⟨_,_,_,_,_,_,post,_,rfl⟩ _; exact post

theorem run_le (code : Matched.Blocks im b) (pc : s.pc = loc b 324)
    (h : Bounds g p m) (v : Live g p m n s xs i j) (le : turns g i j ≤ fuel) :
    Travel im b g p m n fuel s xs := by
  induction fuel generalizing s xs n i j with
  | zero => have := v.cur.col; unfold turns at le; omega
  | succ fuel ih =>
    obtain ⟨u,ys,k,st,bound,action,regs,frame,dest⟩ := step code pc h v
    refine advance pc v st bound action regs frame ?_
    cases dest with
    | again here live count drop => exact ih here live (by omega)
    | done here ready fields => exact finish code here ready fields fuel
    | request here pair live right _ =>
      have := TopBatch.Next.next_col (i := i) right
      exact issue code here pair h live (fun _ _ next cur => ih next cur (by omega))

theorem run (code : Matched.Blocks im b) (pc : s.pc = loc b 324)
    (h : Bounds g p m) (v : Live g p m n s xs i j) :
    Travel im b g p m n (turns g i j) s xs := run_le code pc h v le_rfl
end
section
open TopBatch (w read Valid small completed read_congr)
open TopBatch.Next (Ready Cursor turns preserve)
variable {im : Image} {b : Word} {s t : MachineState} {g : Layout}
variable {p m : Nat}

structure Input (g : Layout) (p m : Nat) (s : MachineState) : Prop extends Bounds g p m where
  frame : s.getReg .x4 = w g.f
  nonroot : s.getReg .x4 ≠ s.getReg .x6
  mode : s.getReg .x7 ≠ 0
  ports : TopHash.Ports s
  capacity : 0 < g.cap
  start : read s g.f = g.a
  endEq : read s (g.f+4) = g.a+32*g.r
  kids : read s (g.f+16) = g.kids
  parentEq : read s (g.f+20) = p
  modulus : read s (p+12) = m
  out : read s (g.f+48) = g.d
  empty : read s (g.f+52) = g.d
  stop : read s (g.f+56) = g.d+4*g.cap
  leftStart : read s (g.kids+48) = g.l
  leftEnd : read s (g.kids+52) = g.row g.m
  rightStart : read s (g.kids+112) = g.q
  rightEnd : read s (g.kids+116) = g.col g.n
  left : ∀ i < g.m, TopHash.Span (w (read s (g.row i))) 32
  right : ∀ j < g.n, TopHash.Span (w (read s (g.col j))) 32

theorem complete (g : Layout) (s : MachineState) (z : Nat)
    (ok : Valid z) (ne : z ≠ g.f+44) : read (completed s g.f) z = read s z := by
  have := g.frame.2.1; have := g.frame.2.2; have := g.children.2; have := g.slots.2; have := g.array.2
  exact TopBatch.read_other _ _ ⟨by omega,by omega⟩ ok (Ne.symm ne)

theorem Input.initial (h : Input g p m s) : TopBatch.Next.Initial g s := by
  obtain ⟨_,af,fk⟩ := g.frame; obtain ⟨ak,ka⟩ := g.children
  have := g.slots.2; have := g.array.2
  have eq := complete g s
  refine ⟨h.frame,h.nonroot,h.mode,h.capacity,h.kids,
    (eq _ ⟨by omega,by omega⟩ (by omega)).trans h.leftStart,
    (eq _ ⟨by omega,by omega⟩ (by omega)).trans h.leftEnd,
    ⟨(eq _ ⟨af,by omega⟩ (by omega)).trans h.start,
      (TopBatch.read_same s _ (s.getWord32 _).isLt).trans h.endEq,
      (eq _ ⟨by omega,by omega⟩ (by omega)).trans h.out,
      (eq _ ⟨by omega,by omega⟩ (by omega)).trans h.stop,
      (eq _ ⟨by omega,by omega⟩ (by omega)).trans h.rightStart,
      (eq _ ⟨by omega,by omega⟩ (by omega)).trans h.rightEnd,?_,?_⟩,
    (eq _ ⟨by omega,by omega⟩ (by omega)).trans h.empty⟩
  · intro i lt
    obtain ⟨al,lo,hi⟩ := g.left; have v := h.left i lt
    unfold TopBatch.Next.Layout.row at v ⊢
    rw [eq _ ⟨by omega,by omega⟩ (by omega)]; exact ⟨by have := v.align; omega,v.hi⟩
  · intro j lt
    obtain ⟨al,lo,hi⟩ := g.right; have v := h.right j lt
    unfold TopBatch.Next.Layout.col at v ⊢
    rw [eq _ ⟨by omega,by omega⟩ (by omega)]; exact ⟨by have := v.align; omega,v.hi⟩

theorem Input.fields (h : Input g p m s) (regs : RegsPreserved TopCombine.scratch s t)
    (mem : t.mem = (completed s g.f).mem) : Fields g p m g.r t := by
  obtain ⟨_,af,fk⟩ := g.frame; obtain ⟨lo,ap,sep⟩ := h.parent
  have := g.children.2; have := g.slots.2; have := g.array.2
  have eq (z : Nat) (v : Valid z) (ne : z ≠ g.f+44) :
      read t z = read s z := (read_congr mem z).trans (complete g s z v ne)
  refine ⟨⟨(regs _ (by decide)).trans h.ports.mode,(regs _ (by decide)).trans h.ports.src,
    (regs _ (by decide)).trans h.ports.bytes,(regs _ (by decide)).trans h.ports.dst,
    (regs _ (by decide)).trans h.ports.radix⟩,
    (eq _ ⟨by omega,by omega⟩ (by omega)).trans h.parentEq,
    (eq _ ⟨by omega,by omega⟩ (by omega)).trans h.modulus,
    (eq _ ⟨by omega,by omega⟩ (by omega)).trans h.endEq,?_,?_⟩
  · intro i lt
    obtain ⟨al,l,hi⟩ := g.left; have v := h.left i lt
    unfold TopBatch.Next.Layout.row at v ⊢
    rw [eq _ ⟨by omega,by omega⟩ (by omega)]; exact ⟨v.lo,by have := v.hi; omega,v.align⟩
  · intro j lt
    obtain ⟨al,l,hi⟩ := g.right; have v := h.right j lt
    unfold TopBatch.Next.Layout.col at v ⊢
    rw [eq _ ⟨by omega,by omega⟩ (by omega)]; exact ⟨v.lo,by have := v.hi; omega,v.align⟩

def setup (g : Layout) := if 0 < g.m then 11 else 10
def comparisons (g : Layout) := (g.n+1)*g.m

theorem Input.setup_step (code : Matched.Blocks im b) (pc : s.pc = loc b 300) (h : Input g p m s) :
    ∃ t, Steps im s (setup g) (setup g) t ∧ RegsPreserved TopCombine.scratch s t ∧
      t.mem = (completed s g.f).mem ∧
      ((t.pc = loc b 324 ∧ Live g p m g.r t [] 0 0 ∧ turns g 0 0 = comparisons g) ∨
       (t.pc = loc b 351 ∧ Ready g t [] ∧ Fields g p m g.r t)) := by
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
    have turns0 : turns g 0 0 = comparisons g := by
      unfold turns comparisons
      rw [Nat.sub_zero,Nat.sub_zero,← Nat.mul_succ,show (g.m-1).succ = g.m by omega]
    rw [setup,if_pos live]
    exact ⟨v,st.trans init,both,same,.inl ⟨next,⟨start,h.fields both same,le_rfl⟩,turns0⟩⟩
  · have jump := TopCombine.end_left code.batch.combine here (by rw [test,decide_eq_false live])
    let v := u.setPC (loc b 351)
    have regs : RegsPreserved TopCombine.scratch s v := reg
    rw [setup,if_neg live]
    exact ⟨v,st.trans jump,regs,mem,.inr ⟨rfl,ready.move (fun _ _ => rfl) rfl,h.fields regs mem⟩⟩

theorem begin_batch (code : Matched.Blocks im b) (pc : s.pc = loc b 300) (h : Input g p m s) :
    ∃ t, Steps im s (setup g) (setup g) t ∧ RegsPreserved TopCombine.scratch s t ∧
      t.mem = (completed s g.f).mem ∧ Travel im b g p m g.r (comparisons g) t [] := by
  obtain ⟨t,st,regs,mem,hstep⟩ := h.setup_step code pc
  refine ⟨t,st,regs,mem,?_⟩
  rcases hstep with ⟨next,first,turns0⟩ | ⟨next,buf,flds⟩
  · rw [← turns0]; exact run code next h.toBounds first
  · exact finish code next buf flds _
end
#print axioms Input.initial
#print axioms begin_batch
end Alias29.U2752.HT3.Loop
