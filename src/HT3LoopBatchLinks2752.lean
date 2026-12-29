import HT3LoopPointerHistory2752

/-! Start the link invariant at the actual full entry. Setup changes
only COMPLETE and cannot go directly to the HASH request. -/
namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read Valid w small)
open TopCombine (loc)
open TopHash (start slot)
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1650000

variable {im : Image} {b : Word} {s t u v : MachineState} {g : Layout}
variable {p m n i j k : Nat} {xs ys : Items} {c : ExecCost} {a : BitVec 256}

private theorem start_turn (code : Matched.Blocks im b) (pc : s.pc = loc b 300)
    (h : Input g p m s) :
    ∃ t, Steps im s (setup g) (setup g) t ∧ t.mem = (TopBatch.completed s g.f).mem ∧
      t.pc ≠ loc b 240 := by
  obtain ⟨u,st,here,ready,_,mem,cur⟩ := TopBatch.Next.load code.batch pc h.initial
  have bound := g.left.2.2
  have test : TopCombine.leftMore u = decide (0 < g.m) := by
    rw [TopCombine.leftMore,cur,ready.ctl.limit,BitVec.ult,TopBatch.Next.Layout.row,
      small (by omega),small (by omega)]
    exact decide_eq_decide.mpr (by omega)
  by_cases live : 0 < g.m
  · obtain ⟨v,init,next,e,_⟩ := TopCombine.begin_right code.batch.combine here
      (by rw [test,decide_eq_true live]) ready.ctl.kidsSpan
    rw [setup,if_pos live]
    exact ⟨v,st.trans init,e.mem.trans mem,fun eq =>
      absurd ((BitVec.add_right_inj b).mp (next.symm.trans eq)) (by decide)⟩
  · have jump := TopCombine.end_left code.batch.combine here (by rw [test,decide_eq_false live])
    rw [setup,if_neg live]
    exact ⟨u.setPC (loc b 351),st.trans jump,mem,fun eq =>
      absurd ((BitVec.add_right_inj b).mp (show loc b 351 = loc b 240 from eq)) (by decide)⟩

theorem Batch.linked (batch : Batch im b g p m s t ys c)
    (code : Matched.Blocks im b) (pc : s.pc = loc b 300) (h : Input g p m s) :
    LinkedPrefix g s t (g.r+c.blocks) ys := by
  obtain ⟨u,_,st,tr,rfl⟩ := batch.trace
  obtain ⟨v,init,mem,startPC⟩ := start_turn code pc h
  have same : u = v := by
    have e := congrArg (evalWithAnswerFn (fun _ => 0)) ((st.execute 0).symm.trans (init.execute 0))
    rw [show Riscv.execute im 0 u = pure _ from rfl,show Riscv.execute im 0 v = pure _ from rfl,
      map_pure,map_pure] at e
    exact congrArg Execution.state e
  subst v
  have := g.frame.2.1
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  have := g.array.2
  simp only [ExecCost.add,Nat.zero_add]
  refine tr.linked code h.toBounds ?_ ⟨⟨le_rfl,by omega⟩,?_,?_⟩ (fun eq => (startPC eq).elim)
  · intro q ok high
    exact (TopBatch.read_congr mem _).trans (complete g s q ok (by omega))
  · intro q m
    cases m
  · intro k lt
    obtain ⟨pos,_,_⟩ := link_bounds (k := k) h.toBounds (by omega)
    refine .inl ⟨lt,(congrFun mem _).trans ?_⟩
    exact TopBatch.mem_other _ _ (n := g.f+44) ⟨by omega,by omega⟩ _ (by omega)

#print axioms Batch.linked
end Alias29.U2752.HT3.Loop
