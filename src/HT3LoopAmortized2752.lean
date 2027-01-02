import HT3LoopTurn2752

set_option maxRecDepth 8500
set_option maxHeartbeats 1450000
namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
section
open TopBatch (Items w small)
open TopBatch.Next (Query Cursor)
open TopCombine (loc)
variable {im : Image} {b : Word} {s t u v : MachineState} {g : Layout}
variable {p m n i j k fuel : Nat} {xs ys zs : Items} {c : ExecCost}

private theorem same_end (l : Steps im s k k t) (r : Steps im s k k u) : t = u := by
  have eq := congrArg (evalWithAnswerFn (fun _ => 0)) ((l.execute 0).symm.trans (r.execute 0))
  rw [show Riscv.execute im 0 t = pure _ from rfl,show Riscv.execute im 0 u = pure _ from rfl,
    map_pure,map_pure] at eq
  exact congrArg Execution.state eq

theorem issue_cursor (code : Matched.Blocks im b) (pc : s.pc = loc b 324)
    (cur : Cursor g s xs i j) (more : j < g.n)
    (q : Query g s u i j) (miss : TopCombine.Skipped u g.r)
    (run : Steps im s (11 + (TopCombine.cost u g.r + 1)) (11 + (TopCombine.cost u g.r + 1)) t) :
    t.pc = loc b 240 ∧ Cursor g t xs i (j+1) := by
  obtain ⟨v,cmp,next,_,mem,left,right,here⟩ := TopBatch.Next.compare_one code.batch pc cur more
  rw [if_neg (by rw [q.equal]; simp)] at here
  obtain ⟨z,openOld,lookup,st,start,last⟩ := TopCombine.old_start code.batch.combine here
    next.ready.ctl.ne next.ready.ctl.frameSpan
  rw [next.ready.ctl.frame,show w g.f + 0 = w g.f from BitVec.add_zero _,
    TopBatch.word_read,next.ready.data.start] at start
  rw [next.ready.ctl.frame,show w g.f + 44 = w (g.f+44) from bv_ofNat_add _ _,
    TopBatch.word_read,next.ready.data.complete] at last
  have actual : Query g s z i j :=
    ⟨st.mem.trans mem,q.equal,st.ptrL.trans left,st.ptrR.trans right,start,last⟩
  have ready := next.advance st.kept st.mem
  have slots := g.slots.2
  have bound := g.array.2
  have space : TopCombine.span (z.getReg .x8) (32*g.r) := by
    rw [start,TopCombine.span,small (by omega),MEMORY_BYTES]
    exact ⟨g.slots.1,by omega⟩
  have lim : (z.getReg .x9).toNat = (z.getReg .x8).toNat + 32*g.r := by
    rw [last,start,small (by omega),small (by omega)]
  obtain ⟨w,k,tail,_,regs,result⟩ :=
    TopCombine.oldPairs code.batch.combine lookup g.r space lim ready.writable
  rcases result with ⟨_,rfl,exit,same⟩|⟨i,lt,_,hit,_⟩
  · have path := (cmp.trans openOld).trans tail
    rw [(same_query actual q g.r).2] at path
    have eq := same_end run path
    subst t
    exact ⟨exit,ready.advance regs same⟩
  exact False.elim ((miss i lt).2 ((same_query actual q i).1.mp hit))
end
section
open TopBatch (Items small)
open TopBatch.Next (Action Query Cursor turns)
open TopCombine (loc)
variable {im : Image} {b : Word} {s t u v : MachineState} {g : Layout}
variable {p m n i j k fuel : Nat} {xs ys zs : Items} {c : ExecCost}

def pendingLookup (b : Word) (g : Layout) (s : MachineState) : Nat :=
  if s.pc = loc b 240 then 7*g.r+4 else 0

def Allowance (b : Word) (g : Layout) (s : MachineState) (fuel : Nat) : Prop :=
  s.pc = loc b 351 ∨ ∃ xs i j, Cursor g s xs i j ∧ turns g i j ≤ fuel

theorem Allowance.atCursor (a : Allowance b g s fuel) (pc : s.pc ≠ loc b 351)
    (cur : Cursor g s xs i j) : turns g i j ≤ fuel := by
  obtain ⟨_,x,y,v,le⟩ := a.resolve_left pc
  have l := congrArg BitVec.toNat (v.left.symm.trans cur.left)
  have r := congrArg BitVec.toNat (v.right.symm.trans cur.right)
  have hi := g.left.2.2
  have top := g.right.2.2
  have := v.row
  have := v.col
  have := cur.row
  have := cur.col
  unfold TopBatch.Next.Layout.row at l
  unfold TopBatch.Next.Layout.col at r
  rw [small (by omega),small (by omega)] at l r
  have hx : x = i := by omega
  have hy : y = j := by omega
  rwa [hx,hy] at le

theorem turn_cost (code : Matched.Blocks im b)
    (pc : s.pc = loc b 324) (v : Live g p m n s xs i j) (run : Steps im s k k u)
    (a : Action g s xs i j ys k) (rest : History im b g p m n u ys t zs c)
    (le : turns g i j ≤ fuel+1) :
    Allowance b g u fuel ∧
    k + (7*g.r+8)*xs.length ≤ 8 + (7*g.r+8)*ys.length + pendingLookup b g u := by
  obtain ⟨_,_,turn⟩ := turn_replay code pc v run a rest
  have next (no : ∀ z, j < g.n → Query g s z i j → TopCombine.Skipped z g.r → False) :
      Allowance b g u fuel := by
    cases turn.dest with
    | again _ cur drop => exact .inr ⟨_,_,_,cur,by omega⟩
    | filter here => exact .inl here
    | matched _ more fresh =>
      obtain ⟨z,q,miss⟩ := fresh
      exact False.elim (no z more q miss)
  cases a with
  | last stop _ | reset stop _ => exact ⟨next (by intros; omega),by omega⟩
  | skip _ ne => exact ⟨next (fun _ _ q _ => ne q.equal),by omega⟩
  | @issue z more q miss =>
    obtain ⟨here,cur⟩ := issue_cursor code pc v.cur more q miss run
    have drop := TopBatch.Next.next_col (i := i) more
    refine ⟨.inr ⟨_,_,_,cur,by omega⟩,?_⟩
    rw [pendingLookup,if_pos here]
    have := (TopCombine.bounds z g.r).2
    omega
  | @reuse z l _ q lt _ hit =>
    refine ⟨next (fun _ _ r miss => (miss l lt).2 ((same_query q r l).1.mp hit)),?_⟩
    have := (TopCombine.bounds z l).2
    rw [TopBatch.Next.extend_length,Nat.mul_succ]
    split <;> omega
end
section
open TopBatch (Items filterCost)
open TopBatch.Next (Cursor turns)
variable {im : Image} {b : Word} {s t u v : MachineState} {g : Layout}
variable {p m n i j k fuel : Nat} {xs ys zs : Items} {c : ExecCost}

def insertionCost (n fresh : Nat) :=
  (7*n+54)*fresh + 7*(fresh*(fresh-1)/2)

private theorem add_record (n f : Nat) :
    insertionCost n (1+f) = 7*n+54 + insertionCost (n+1) f := by
  have square : (f+1)*f = f*(f-1)+f+f := by
    cases f with
    | zero => rfl
    | succ k =>
      rw [Nat.succ_sub_one,Nat.succ_mul (k+1) (k+1),Nat.mul_succ (k+1) k]
  have tri : (f+1)*((f+1)-1)/2 = f*(f-1)/2+f := by
    rw [Nat.add_sub_cancel,square]
    omega
  rw [insertionCost,insertionCost,Nat.add_comm 1 f,Nat.mul_succ,tri,
    show 7*(n+1)+54 = (7*n+54)+7 by omega,Nat.add_mul (7*n+54) 7 f]
  omega

theorem History.allowance (tr : History im b g p m n s xs t ys c) :
    Allowance b g s (comparisons g) := by
  have start {x y : Nat} (cur : Cursor g s xs x y) : Allowance b g s (comparisons g) := by
    refine .inr ⟨_,_,_,cur,?_⟩
    have row := cur.row
    have le := Nat.mul_le_mul_left (g.n+1) (show g.m-1-x+1 ≤ g.m by omega)
    rw [Nat.mul_succ] at le
    unfold turns comparisons
    omega
  cases tr with
  | finish pc => exact .inl pc
  | turn _ live => exact start live.cur
  | insert _ live => exact start live.cur

theorem History.amortized (tr : History im b g p m n s xs t ys c)
    (code : Matched.Blocks im b) (h : Bounds g p m) (ok : Allowance b g s fuel) :
    c.steps + (7*g.r+8)*xs.length + pendingLookup b g s ≤
      8*fuel + (7*g.r+16)*ys.length + insertionCost n c.blocks + 10 := by
  induction tr generalizing fuel with
  | @finish n s t xs pc ready =>
    have blank : pendingLookup b g s = 0 := by
      rw [pendingLookup,pc,if_neg]
      exact fun eq => absurd ((BitVec.add_right_inj b).mp eq) (by decide)
    have count := TopBatch.survivors_length xs
    simp only [blank,insertionCost,Nat.mul_zero,TopBatch.filterCost,TopBatch.price,
      TopBatch.endCost,Nat.add_mul]
    split <;> omega
  | @turn n i j k s u t xs ys zs c pc live run action rest ih =>
    have le := ok.atCursor (by
      rw [pc]
      exact fun eq => absurd ((BitVec.add_right_inj b).mp eq) (by decide)) live.cur
    have blank : pendingLookup b g s = 0 := by
      rw [pendingLookup,pc,if_neg]
      exact fun eq => absurd ((BitVec.add_right_inj b).mp eq) (by decide)
    cases fuel with
    | zero => have := live.cur.col; unfold turns at le; omega
    | succ f =>
      obtain ⟨next,price⟩ := turn_cost code pc live run action rest le
      have bound := ih next
      simp only [ExecCost.add,blank,Nat.zero_add]
      omega
  | @insert n i j k s u t xs ys c pc live _ _ _ _ saved cost _ ih =>
    have le := ok.atCursor (by
      rw [pc]
      exact fun eq => absurd ((BitVec.add_right_inj b).mp eq) (by decide)) live.cur
    have next : Allowance b g u fuel := by
      obtain ⟨_,_,_,_,dest⟩ := updated h live saved
      rcases dest with ⟨_,cur⟩|⟨here,_⟩
      · exact .inr ⟨_,_,_,cur,le⟩
      exact .inl here
    have bound := ih next
    rw [refresh_length,Nat.mul_succ] at bound
    obtain ⟨z,lt,charge⟩ := cost
    simp only [ExecCost.add,Nat.zero_add,add_record,pendingLookup,if_pos pc]
    unfold Matched.writeCost at charge
    split at charge <;> omega
end
section
open TopBatch (Items)
variable {im : Image} {b : Word} {s t u v : MachineState} {g : Layout}
variable {p m n i j k fuel : Nat} {xs ys zs : Items} {c : ExecCost}

theorem insertionCost_le {fresh cap : Nat} (le : fresh ≤ cap) (r : Nat) :
    insertionCost r fresh ≤ (7*(r+cap)+47)*fresh := by
  cases fresh with
  | zero => simp [insertionCost]
  | succ k =>
    have hi := Nat.mul_le_mul_right (k+1) (show 7*r+54+7*k ≤ 7*(r+cap)+47 by omega)
    rw [Nat.add_mul (7*r+54) (7*k) (k+1),Nat.mul_assoc 7 k (k+1)] at hi
    rw [insertionCost,Nat.succ_sub_one,Nat.mul_comm (k+1) k]
    omega

theorem Batch.amortized_exact (batch : Batch im b g p m s t ys c)
    (code : Matched.Blocks im b) (h : Bounds g p m) :
    c.steps ≤ setup g + 8*comparisons g + (7*g.r+16)*ys.length +
      insertionCost g.r c.blocks + 10 := by
  obtain ⟨_,_,_,tr,rfl⟩ := batch.trace
  have bound := tr.amortized code h tr.allowance
  simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at bound
  simp only [ExecCost.add,Nat.zero_add]
  omega

theorem Batch.amortized (batch : Batch im b g p m s t ys c)
    (code : Matched.Blocks im b) (h : Input g p m s) :
    c.steps ≤ setup g + 8*comparisons g + (7*g.r+16)*ys.length +
      (7*(g.r+g.cap)+47)*c.blocks + 10 := by
  have exactCost := batch.amortized_exact code h.toBounds
  have linear := insertionCost_le batch.blocks g.r
  omega

def amortizedBudget (g : Layout) (fresh : Nat) :=
  setup g + 8*comparisons g + (7*g.r+16)*g.cap + (7*(g.r+g.cap)+47)*fresh + 10

theorem Batch.amortized_cap (batch : Batch im b g p m s t ys c)
    (code : Matched.Blocks im b) (h : Input g p m s) :
    c.steps ≤ amortizedBudget g c.blocks := by
  have price := batch.amortized code h
  have pointer := Nat.mul_le_mul_left (7*g.r+16) batch.size
  unfold amortizedBudget
  omega
end
#print axioms insertionCost_le
#print axioms Batch.amortized_exact
#print axioms Batch.amortized
#print axioms Batch.amortized_cap
end Alias29.U2752.HT3.Loop
