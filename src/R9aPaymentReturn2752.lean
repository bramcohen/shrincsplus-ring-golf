import R9aPaymentInduct2752
import SignLogRingReadSeek2752
import SignLogRetainedHead2752
import R9aPaymentChain2752
import SignLogSelectedWitness2752
import SignLogPhysicalOffer2752
import SignLogCapIssueRingFrame2752

/-! See docs/reduction/R9aPaymentSearch2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open PathWire (profile)
open PathWire.Selected (Offer)
open SignerLog.CapIssue (Arrived arrived_of_prefix)
open SignerLog.CapIssue.Payment (join)
open Issue (Prefix ownerStop haltRun)
open Issue.Opening (log_not_issued)
open LogCap (HasCounts)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {x : Paid} {s t u d w z a b : MachineState} {y : ℕ}

theorem AtSelection.offer (sel : AtSelection x s t) :
    Offer s t (profile x.p) x.rowIndex x.h x.r := by
  obtain ⟨d,w,y,u,z,a,b,launch,f,_,_,_,_,keep,roots,reads,chosen⟩ := sel
  exact f.physicalOffer launch keep roots reads chosen.done chosen.hit

theorem Front.pairReceipts (f : Front x d w y u s a b) (launch : Launch x d w)
    (ready : nextReady x d w .ht0 y u) (rows : OrdinaryRows x a) :
    receiptBudget x.h x.p (AtPair x a b) s (model x y) 700000000 CYCLE_LIMIT := by
  have tail := Live.pairedReceipts f rows launch ready (startupBanksOfPaid x).2
  obtain ⟨i,left,il⟩ := f.actualTrace
  obtain ⟨j,path,jl⟩ := f.permittedRun
  have room : 33688580 ≤ CYCLE_LIMIT := by decide
  have both := goodTrans x.h ownerStop (.leaf x.p) _ _ _ _ _ f.jump path
  exact tail.prepend left f.lower f.counts f.kept both (by omega) (by omega)

#print axioms Front.pairReceipts

theorem Front.receipts (f : Front x d w y u s a b) (launch : Launch x d w)
    (ready : nextReady x d w .ht0 y u) (rows : OrdinaryRows x a) :
    receiptBudget x.h x.p (AtSelection x) s (model x y) 700000000 CYCLE_LIMIT := by
  obtain ⟨i,j,n,m,li,rj,success | failure⟩ := f.pairReceipts launch ready rows
  · obtain ⟨⟨v,l,r,pre,post,eq,sel⟩,rest⟩ := success
    exact ⟨i,j,n,m,li,rj,.inl ⟨⟨v,l,r,pre,post,eq,d,w,y,u,s,a,b,launch,f,ready,sel⟩,rest⟩⟩
  · exact ⟨i,j,n,m,li,rj,.inr failure⟩

theorem frameAtReturn (fr : LowerFrame s t) (cf : countFrame s t) :
    ∀ q, LogCap.FrameWord q → t.getMem q = s.getMem q := by
  rintro q (((retry|other)|count)|region|e|e|e)
  · exact fr.route q (.inl retry)
  · exact fr.route q (.inr (.inr (.inl other)))
  · exact cf q count
  · rcases region with row|pair|log
    · exact fr.route q (.inr (.inl (.inl row)))
    · exact fr.route q (.inr (.inl (.inr pair)))
    · exact fr.full q (.inr (.inr (.inl (.inr log))))
  · subst q
    exact fr.route _ (.inr (.inr (.inr (.inl (by unfold Attached.Route.Counter; decide)))))
  · subst q
    exact fr.route _ (.inr (.inr (.inr (.inl (by unfold Attached.Route.Counter; decide)))))
  · subst q
    exact fr.route _ (.inr (.inr (.inr (.inr (by unfold Attached.Route.Fields; decide)))))

theorem zeroCaller (c : RetryCut t .owner 49) :
    ∃ r : Refusal.Row, failedStage r = .owner ∧ t.pc = r.caller ∧ t.getReg .x10 = 0 := by
  generalize e : (Uniform2754.Calls.Digest.Stage.owner) = st at c
  cases c with
  | zero r pc status => exact ⟨r,e.symm,pc,status⟩

theorem modelZero {v : MachineState} {j n : ℕ}
    (path : good x.h ownerStop (.leaf x.p) (model x y) v j)
    (cut : RetryCut v .owner n) (room : j+(n-45) ≤ CYCLE_LIMIT) :
    (evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = none := by
  obtain ⟨e,pz,tz,pcz,_,_,_⟩ := ownerCut x.h v n cut
  have right := goodTrans x.h ownerStop (.leaf x.p) _ _ _ _ _ path ⟨pz,[],tz,by simp⟩
  have done : Issue.Endpoint image ownerStop e := .inl (.inl pcz)
  cases eq : (evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 with
  | none => rfl
  | some val =>
    cases val
    have hit := Issue.owner_issue (h := x.h) (v := x.v) (r := x.r) (a := x.a)
      (p := x.p) (target := y) eq
    have state := (Issue.owner_result right.1 done room).1
    unfold model at state
    rw [state,log_not_issued e pcz] at hit
    contradiction

#print axioms AtSelection.offer
#print axioms Front.receipts
#print axioms frameAtReturn
#print axioms zeroCaller
#print axioms modelZero
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
