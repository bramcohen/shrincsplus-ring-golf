import SignLogHT3HeapJoin2752
import SignLogHT3HeapFirst2752
import SignLogHT3HeapOffer2752

/-! See SignLogHT3HeapReturn2752, SignLogHT3BatchDescent2752 and SignLogHT3HeapCost2752. -/
namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Frames (addr)
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 9000

structure Start (b : Word) (E : MachineState) (T : Leaves) (s : MachineState) : Prop where
  seek : At (TopCombine.loc b 141) T 1 rootShapes.1 rootShapes.2 false s
    ⟨St.init rootShapes.1,St.init rootShapes.2,0,[]⟩
  last : s.getReg .x28 = addr 823
  outs : PendingOutputs s 823
  kept : Kept E s

variable {E s : MachineState} {im : Image} {b : Word} {T : Leaves} {A H : Heap} {x : Half}

theorem root_exit (v : State b E T A 1 s H)
    (code : HT3.Matched.Blocks im b) (rc : TopCall.Code im b) :
    SimRun im s (pure (rootPick H)) 412807026 (fun t o _ => Exit E t o) := by
  obtain ⟨t,k,path,bound,offer⟩ := v.offer code.batch
  obtain ⟨u,n,last,le,done⟩ := offer.finish rc
  refine (SimRun.of_steps_val _ (path.trans last)).conseq (by omega) ?_
  rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
  exact done

theorem recovery (v : State b E T (retryHeap x) 823 s (retryHeap x))
    (code : HT3.Matched.Blocks im b) (rc : TopCall.Code im b) :
    SimRun im s (recover T x) (budget 822 + 412807026) (fun t o _ => Exit E t o) := by
  have down := State.down code 822 le_rfl v
  change SimRun im s (batchDown T 822 (retryHeap x) >>= fun G => pure (rootPick G)) _ _
  refine (SimRun.bind down (ideal₂ := fun G => pure (rootPick G)) (m₂ := 412807026)
    (P₂ := fun _ _ _ t o _ => Exit E t o)
    (fun _ _ _ ready _ => root_exit ready code rc)).conseq le_rfl ?_
  rintro _ _ _ ⟨_,_,_,_,_,_,done,_,_⟩ _
  exact done

def walkBudget := rootBound + (budget 822 + 412807026)

theorem walk (code : HT3.Matched.Blocks im b) (rc : TopCall.Code im b)
    (start : Start b E T s) :
    SimRun im s (fullPass T) walkBudget (fun t o _ => Exit E t o) := by
  unfold fullPass
  have beginRun := first_indexed code rc T start.seek
  refine (SimRun.bind beginRun (m₂ := budget 822 + 412807026)
    (P₂ := fun _ _ _ t o _ => Exit E t o) ?_).conseq le_rfl ?_
  · rintro t outcome _ ⟨ro,extra⟩ _
    rcases outcome with ⟨a,c⟩|x
    · obtain ⟨_,regs,mem,terminal⟩ := ro
      have offer : Offer b E t (some (a,c)) :=
        ⟨start.kept.fill regs mem,terminal,fun _ => ⟨extra.1,extra.2.1,extra.2.2.1,extra.2.2.2.1⟩,
          fun _ h => by cases h; exact extra.2.2.2.2⟩
      obtain ⟨u,k,path,bound,done⟩ := offer.finish rc
      refine (SimRun.of_steps_val _ path).conseq (bound.trans (le_trans (by decide : 10 ≤ 412807026) (Nat.le_add_left _ _))) ?_
      rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
      exact done
    · exact recovery (retry_start start.kept start.last start.outs ro extra) code rc
  · rintro _ _ _ ⟨_,_,_,_,_,_,done,_,_⟩ _
    exact done

#print axioms root_exit
#print axioms recovery
#print axioms walk
end Alias29.U2752.Top.Mem.SignerHeap
