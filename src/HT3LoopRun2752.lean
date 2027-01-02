import HT3LoopCost2752

/-! Follow each possible HASH reply with its own continuation.
Rows and comparisons consume a fixed finite budget independently
of the data, even if every hit requires a fresh record. -/
namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items)
open TopBatch.Next (turns)
open TopCombine (loc)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1600000

variable {im : Image} {b : Word} {s : MachineState} {g : Layout}
variable {p m n i j fuel : Nat} {xs : Items}

theorem issue (code : Matched.Blocks im b) (pc : s.pc = loc b 240) (pair : TopHash.PairReady s)
    (h : Bounds g p m) (v : Live g p m n s xs i j)
    (cont : ∀ (u : MachineState) (ys : Items), u.pc = loc b 324 → Live g p m (n+1) u ys i j →
      Travel im b g p m (n+1) fuel u ys) :
    Travel im b g p m n fuel s xs := by
  have here : s.pc = loc b 206 + 136 := by rw [pc,loc,loc,BitVec.add_assoc]; rfl
  have call := pair.call code.hash here
  have room := v.cur.room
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
    refine ⟨ideal,(SimRun.steps_then st sim).conseq ?_ ?_⟩
    · rw [refresh_length]; exact Nat.add_le_add_right le _
    rintro t ys _ ⟨c,out,_,rfl⟩ _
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
  choose tail sims using tails
  have chain := SimRun.bind (ideal₂ := tail) (m₂ := budget)
    (P₂ := fun _ _ c t ys c' => Post im b g p m n fuel s xs t ys (c.add c')) call.sim
    (by rintro _ a _ ⟨rfl,rfl⟩ _; exact sims a)
  refine ⟨_,chain.conseq ?_ ?_⟩
  · unfold budget price
    rw [show g.cap-xs.length = g.cap-(xs.length+1)+1 by omega,Nat.mul_succ]; omega
  · rintro t ys _ ⟨_,_,_,_,_,_,post,_,rfl⟩ _
    exact post

theorem run_le (code : Matched.Blocks im b) (pc : s.pc = loc b 324)
    (h : Bounds g p m) (v : Live g p m n s xs i j) (le : turns g i j ≤ fuel) :
    Travel im b g p m n fuel s xs := by
  induction fuel generalizing s xs n i j with
  | zero =>
    have := v.cur.col
    unfold turns at le; omega
  | succ fuel ih =>
    obtain ⟨u,ys,k,st,bound,action,regs,frame,dest⟩ := step code pc h v
    refine advance pc v st bound action regs frame ?_
    cases dest with
    | again here live count drop => exact ih here live (by omega)
    | done here ready fields => exact finish code here ready fields fuel
    | request here pair live right _ =>
      have drop := TopBatch.Next.next_col (i := i) right
      exact issue code here pair h live (fun _ _ next cur => ih next cur (by omega))

theorem run (code : Matched.Blocks im b) (pc : s.pc = loc b 324)
    (h : Bounds g p m) (v : Live g p m n s xs i j) :
    Travel im b g p m n (turns g i j) s xs := run_le code pc h v le_rfl

#print axioms run_le
#print axioms issue
#print axioms run
end Alias29.U2752.HT3.Loop
