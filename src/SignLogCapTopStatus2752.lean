import SignLogHT3HeapWalk2752

/-! Carry the zero status out of the same heap simulation.
See docs/reduction/LogCapTopPath2752.md. -/
namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Frames (addr)
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 9000


structure Status (E t : MachineState) (o : Option (Tree × Tree)) : Prop
    extends Exit E t o where
  miss : o = none → t.getReg .x10 = 0

variable {E s : MachineState} {im : Image} {b : Word} {T : Leaves} {A H : Heap} {x : Half}

theorem Offer.status {o : Option (Tree × Tree)} (v : Offer b E s o)
    (code : TopCall.Code im b) :
    ∃ t k, Steps im s k k t ∧ k ≤ 10 ∧ Status E t o := by
  cases o with
  | some a =>
    obtain ⟨t,k,path,bound,out⟩ := v.finish code
    exact ⟨t,k,path,bound,out,by intro h; contradiction⟩
  | none =>
    obtain ⟨t,k,path,bound,out⟩ := code.finish v.stop v.kept.saved
    have done : Exit E t none :=
      ⟨out.pc.trans rfl,
       v.kept.move (out.regs _ (by decide)) (out.regs _ (by decide))
         (fun p _ => congrFun out.mem p),by intro a h; contradiction,
       by intro a h; contradiction⟩
    exact ⟨t,k,path,bound,done,fun _ => out.flag⟩

theorem root_status (v : State b E T A 1 s H)
    (code : HT3.Matched.Blocks im b) (rc : TopCall.Code im b) :
    SimRun im s (pure (rootPick H)) 412807026 (fun t o _ => Status E t o) := by
  obtain ⟨t,k,path,bound,offer⟩ := v.offer code.batch
  obtain ⟨u,n,last,le,done⟩ := offer.status rc
  refine (SimRun.of_steps_val _ (path.trans last)).conseq (by omega) ?_
  rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
  exact done

theorem recovery_status (v : State b E T (retryHeap x) 823 s (retryHeap x))
    (code : HT3.Matched.Blocks im b) (rc : TopCall.Code im b) :
    SimRun im s (recover T x) (budget 822 + 412807026) (fun t o _ => Status E t o) := by
  have down := State.down code 822 le_rfl v
  change SimRun im s (batchDown T 822 (retryHeap x) >>= fun G => pure (rootPick G)) _ _
  refine (SimRun.bind down (ideal₂ := fun G => pure (rootPick G)) (m₂ := 412807026)
    (P₂ := fun _ _ _ t o _ => Status E t o)
    (fun _ _ _ ready _ => root_status ready code rc)).conseq le_rfl ?_
  rintro _ _ _ ⟨_,_,_,_,_,_,done,_,_⟩ _
  exact done

theorem walk_status (code : HT3.Matched.Blocks im b) (rc : TopCall.Code im b)
    (start : Start b E T s) :
    SimRun im s (fullPass T) walkBudget (fun t o _ => Status E t o) := by
  unfold fullPass
  have beginRun := first_indexed code rc T start.seek
  refine (SimRun.bind beginRun (m₂ := budget 822 + 412807026)
    (P₂ := fun _ _ _ t o _ => Status E t o) ?_).conseq le_rfl ?_
  · rintro t outcome _ ⟨ro,extra⟩ _
    rcases outcome with ⟨a,c⟩|x
    · obtain ⟨_,regs,mem,terminal⟩ := ro
      have offer : Offer b E t (some (a,c)) :=
        ⟨start.kept.fill regs mem,terminal,fun _ => ⟨extra.1,extra.2.1,extra.2.2.1,extra.2.2.2.1⟩,
          fun _ h => by cases h; exact extra.2.2.2.2⟩
      obtain ⟨u,k,path,bound,done⟩ := offer.status rc
      refine (SimRun.of_steps_val _ path).conseq (bound.trans (le_trans (by decide : 10 ≤ 412807026) (Nat.le_add_left _ _))) ?_
      rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
      exact done
    · exact recovery_status (retry_start start.kept start.last start.outs ro extra) code rc
  · rintro _ _ _ ⟨_,_,_,_,_,_,done,_,_⟩ _
    exact done

#print axioms Offer.status
#print axioms root_status
#print axioms recovery_status
#print axioms walk_status
end Alias29.U2752.Top.Mem.SignerHeap
