import R9aPaymentCheckpoint2752
import R9aPaymentReturn2752

/-! See docs/reduction/R9aPaymentTransitions2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open SignerLog.CapIssue (Arrived arrived_of_prefix)
open SignerLog.CapIssue.Payment (Terminal Transitions atRing selectedStatus)
open SignerLog.Refusal (Row)
open SignerLog.Scan (failedStage)
open SignerLog.History (im)
open Payment (RingCut result)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {x : Paid} {s t u d w a b T : MachineState} {y : ℕ}

def selectedAt (x : Paid) :=
  Terminal x.entry x.tree x.h (Signer.TopTokens.mark x.roots) x.fs x.i x.j x.p

theorem Front.transitions (f : Front x d w y u s a b) (launch : Launch x d w)
    (ready : nextReady x d w .ht0 y u) (rows : OrdinaryRows x a) (T : MachineState) :
    Transitions x.entry x.tree x.h (Signer.TopTokens.mark x.roots) x.fs x.i x.j x.p
      s T (fun z => z = s) (selectedAt x) := by
  have start := LogCap.ring_frame x.scan f.ring f.table
  obtain ⟨t,_,_,_,left,_,alt⟩ := f.receipts launch ready rows
  rcases alt with ⟨⟨q,_,_,pre,_,span,_⟩,_⟩ | ⟨k,_,⟨c,eq⟩,_,sp,fr,cf,_⟩
  · obtain ⟨l,ok,done,hit⟩ := span.selected
    have frame := start.move (frameAtReturn span.lower span.counts) ok.sp
    exact atRing f.ring.pc (arrived_of_prefix pre)
      (.inr ⟨l,ok,frame,selectedStatus done hit⟩)
  · subst k
    obtain ⟨r,ownerRow,pc,zero⟩ := zeroCaller c
    have frame := start.move (frameAtReturn fr cf) sp
    exact atRing f.ring.pc (arrived_of_prefix left.1)
      (.inl ⟨r,ownerRow,pc,frame,.inl zero⟩)

open SignerLog.CapIssue.Payment (ReturnAt Chosen)

theorem retainedOwner (launch : Launch x d w) (cut : RingCut x d w u)
    (run : Arrived u x.h T) (halt : Issued.Halt im T) :
    ∃ s a b, Front x d w (result x .ht0).2.2 u s a b ∧ Arrived s x.h T ∧
      ((∃ t, ReturnAt x.h (fun z => z = s) (selectedAt x) s t ∧ Arrived t x.h T ∧
        ∃ r : Row, failedStage r = .owner ∧
          LogCap.Back x.entry x.tree x.h (Signer.TopTokens.mark x.roots) x.fs x.i x.j x.p r t ∧
          t.getReg .x10 = 0) ∨
       ∃ v t l, Chosen x.h (fun z => z = s) (selectedAt x) s v t l ∧ Arrived t x.h T) := by
  have ready := cut.facts.2.1
  obtain ⟨s,a,b,f,rows⟩ := firstSeeksWithRows launch ready
  have tail := Arrived.peel (arrived_of_prefix f.pre) run halt
  exact ⟨s,a,b,f,tail,SignerLog.CapIssue.Payment.owner x.scan tail halt
    (f.transitions launch ready rows T)⟩

#print axioms Front.transitions
#print axioms retainedOwner
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
