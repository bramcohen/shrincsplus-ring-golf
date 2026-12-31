import SignLogCapMeterState2752
import SignLogCapMeterFirst2752
import SignLogCapTopStatus2752

/-! Both root decisions at the common HT3 price.
See docs/reduction/LogCapMeter2752.md. -/
namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000

variable {E s : MachineState} {im : Image} {b : Word} {T : Leaves} {A H : Heap} {x : Half}

theorem root_metered_exit (v : State b E T A 1 s H)
    (code : HT3.Matched.Blocks im b) (rc : TopCall.Code im b) :
    SimRun im s (pure (rootPick H)) 412807026
      (fun t o c => Status E t o ∧ Meter.Charge 0 0 c) := by
  obtain ⟨t,k,path,bound,offer⟩ := v.offer code.batch
  obtain ⟨u,n,last,le,done⟩ := offer.status rc
  refine (SimRun.of_steps_val _ (path.trans last)).conseq (by omega) ?_
  rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
  exact ⟨done,by simp [Meter.Charge]⟩

theorem recovery_metered (v : State b E T (retryHeap x) 823 s (retryHeap x))
    (code : HT3.Matched.Blocks im b) (rc : TopCall.Code im b) :
    SimRun im s (recover T x) (Meter.budget 822 + 412807026)
      (fun t o c => Status E t o ∧ Meter.Charge 117080 (1935*822) c) := by
  have down := State.down_metered code 822 le_rfl v
  change SimRun im s (batchDown T 822 (retryHeap x) >>= fun G => pure (rootPick G)) _ _
  refine (SimRun.bind down (ideal₂ := fun G => pure (rootPick G)) (m₂ := 412807026)
    (P₂ := fun _ _ _ t o c => Status E t o ∧ Meter.Charge 0 0 c)
    (fun _ _ _ ready _ => root_metered_exit ready.1 code rc)).conseq le_rfl ?_
  rintro _ _ _ ⟨_,_,_,_,⟨_,first⟩,_,⟨done,last⟩,_,rfl⟩ _
  exact ⟨done,by simpa only [Nat.add_zero,Meter.sum_blocks] using first.add last⟩

def meteredBudget := rootBound + (Meter.budget 822 + 412807026)

theorem walk_metered (code : HT3.Matched.Blocks im b) (rc : TopCall.Code im b)
    (start : Start b E T s) :
    SimRun im s (fullPass T) meteredBudget
      (fun t o c => Status E t o ∧ Meter.Charge 176650 (1935*822) c) := by
  unfold fullPass
  have beginRun := first_metered code rc T start.seek
  refine (SimRun.bind beginRun (m₂ := Meter.budget 822 + 412807026)
    (P₂ := fun _ _ _ t o c => Status E t o ∧ Meter.Charge 117080 (1935*822) c)
    ?_).conseq le_rfl ?_
  · rintro t outcome _ ⟨⟨ro,extra⟩,_,_⟩ _
    rcases outcome with ⟨a,c⟩|x
    · obtain ⟨_,regs,mem,terminal⟩ := ro
      have offer : Offer b E t (some (a,c)) :=
        ⟨start.kept.fill regs mem,terminal,fun _ => extra⟩
      obtain ⟨u,k,path,bound,done⟩ := offer.status rc
      refine (SimRun.of_steps_val _ path).conseq
        (bound.trans (le_trans (by decide : 10 ≤ 412807026) (Nat.le_add_left _ _))) ?_
      rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
      exact ⟨done,by simp [Meter.Charge]⟩
    · exact recovery_metered (retry_start start.kept start.last start.outs ro extra) code rc
  · rintro _ _ _ ⟨_,_,f,_,⟨_,eq,bl⟩,_,⟨done,last⟩,_,rfl⟩ _
    have first : Meter.Charge 59570 0 f := ⟨bl,le_of_eq eq.1⟩
    exact ⟨done,first.add last⟩

theorem walk_cycles {c : ExecCost} (run : Meter.Charge 176650 (1935*822) c)
    (steps : c.steps ≤ meteredBudget) : c.cycles + 1 ≤ 6660718945 := by
  unfold meteredBudget rootBound at steps
  rw [Meter.sum_steps] at steps
  obtain ⟨bl,cy⟩ := run
  omega

#print axioms root_metered_exit
#print axioms recovery_metered
#print axioms walk_metered
#print axioms walk_cycles
end Alias29.U2752.Top.Mem.SignerHeap
