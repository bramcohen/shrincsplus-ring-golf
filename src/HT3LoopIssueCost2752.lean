import HT3LoopTurn2752

/-! A recorded unsuccessful lookup in the COMPLETE prefix must reach
the HASH call. The right cursor already points past this comparison
and the output has not grown yet. -/
namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items w small filterCost)
open TopBatch.Next (Action Query Cursor turns)
open TopCombine (loc)
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1450000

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

#print axioms issue_cursor
end Alias29.U2752.HT3.Loop
