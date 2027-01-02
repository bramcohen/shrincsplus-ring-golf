import R9aPaymentChain2752
import R9aPaymentKept2752
import SignLogCapMomentFirstPaidCut2752

/-! The actual paid lower queries through a scan return or owner entrance. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Alias29.U2752.Signer.Scan
open Attached (Layer revealSteps advanceCost)
open Issue (Prefix TracePrefix treeRun unstop_trace)
open Uniform2754.Calls.Digest (Stage)
open SignerLog.Scan (failedStage)
open Signer.TopTokens (mark)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

def QuerySpan (h : Hash) (s t : MachineState) : Prop :=
  ∃ n qs, Prefix image h (fun _ => False) s t n ∧ TracePrefix h (fun _ => False) s t n qs ∧
    ∀ q ∈ qs, unpackWord q.2 0 ≠ 3

theorem QuerySpan.steps {h : Hash} {s t : MachineState} {n c : ℕ}
    (run : Steps image s n c t) : QuerySpan h s t := by
  obtain ⟨path,trace⟩ := LogCap.Price.ordinary_prefix (h := h) run
  exact ⟨n,[],path,trace,by simp⟩

theorem QuerySpan.trans {h : Hash} {s t u : MachineState}
    (a : QuerySpan h s t) (b : QuerySpan h t u) : QuerySpan h s u := by
  obtain ⟨n,qs,pre,trace,tags⟩ := a
  obtain ⟨m,rs,post,tail,more⟩ := b
  refine ⟨n+m,qs++rs,pre.trans post,trace.trans tail,?_⟩
  intro q mem
  exact (List.mem_append.mp mem).elim (tags q) (more q)

def RetryCutWithBank (x : Paid) (t : MachineState) : Prop :=
  ∃ f : Stage, LogCap.Cut (ScanKept x.entry x.tree x.h (mark x.roots) ((x.p,f)::x.fs))
    (x.i+1) (x.j+1) t

variable {x : Paid} {d w u s : MachineState} {l : Layer}

theorem layerTrace (launch : Launch x d w) (bank : BankFrom x.tree x.old)
    (entry : Entry x d w l (input x l) u s) (lead : QuerySpan x.h u s) :
    (∃ t, QuerySpan x.h u t ∧ RetryCutWithBank x t) ∨
    ∃ t v z, QuerySpan x.h u v ∧ HandedAt x d w l (input x l) u s t (result x l).2.2 v z ∧
      ∃ c, Steps image v (revealSteps l + advanceCost l) c z := by
  obtain ⟨t,i,qs,path,trace,room,report,keep,top,allowed,both⟩ :=
    lowerReturnsTraced x d w l (input x l) u s launch entry x.h
  let search : Search x d w l (input x l) u s t :=
    ⟨entry,⟨i,path,room⟩,report,keep,top,qs,allowed,both⟩
  obtain ⟨pre,reads⟩ := unstop_trace path trace
  have body : QuerySpan x.h s t := ⟨i,qs,pre,reads,fun q mem => (allowed q mem).1⟩
  by_cases hit : (result x l).2.1 = true
  · obtain ⟨z,hand,⟨_,_,after⟩,reveal⟩ := search.carryWithSteps hit
    exact .inr ⟨t,_,z,(lead.trans body).trans (.steps after),hand,reveal⟩
  · have zero := search.compare.2 (mt (flag x l).mpr hit)
    have back := LogCap.lower_back x.scan entry.req report search.counts
    obtain ⟨z,_,_,after,cut⟩ := back.zero_kept_steps LogCap.installed (bank.move top.kept) zero
    exact .inl ⟨z,(lead.trans body).trans (.steps after),failedStage (LogCap.lowerRow l),cut⟩

theorem paidLowerTrace (launch : Launch x d w) (bank : BankFrom x.tree x.old) :
    (∃ t, QuerySpan x.h w t ∧ RetryCutWithBank x t) ∨
    ∃ v z, QuerySpan x.h w v ∧ nextReady x d w .ht0 (result x .ht0).2.2 v ∧
      ∃ c, Steps image v (revealSteps .ht0 + advanceCost .ht0) c z := by
  have e2 : Entry x d w .ht2 (input x .ht2) w w :=
    ⟨⟨launch.bank,((BankFrame.attached launch.hit).trans (.of_path launch.frame)).kept⟩,
      launch.bank,rfl,launch.request,launch.counts,⟨0,Prefix.refl,by decide⟩,
      ⟨fun _ _ => rfl,fun _ _ => rfl⟩,.inl ⟨rfl,rfl⟩⟩
  rcases layerTrace launch bank e2 (QuerySpan.steps (.refl w)) with close | ⟨_,v,z,path,a,⟨_,step⟩⟩
  · exact .inl close
  have m := a.step
  have e1 : Entry x d w .ht1 (input x .ht1) v z :=
    ⟨(banksOfStep m).1,(banksOfStep m).2,⟨_,v,m⟩,m.2.2.2.2.1,m.2.2.2.2.2.2.1,
      ⟨567,m.2.2.1,by decide⟩,m.2.2.2.1,.inr m.2.2.2.2.2.1⟩
  rcases layerTrace launch bank e1 (QuerySpan.steps step) with ⟨t,trace,cut⟩ | ⟨_,v',z',trace,b,⟨_,step'⟩⟩
  · exact .inl ⟨t,path.trans trace,cut⟩
  have n := b.step
  have e0 : Entry x d w .ht0 (input x .ht0) v' z' :=
    ⟨(banksOfStep n).1,(banksOfStep n).2,⟨_,v,z,_,v',m,n⟩,n.2.2.2.2.1,n.2.2.2.2.2.2.1,
      ⟨346,n.2.2.1,by decide⟩,n.2.2.2.1,.inr n.2.2.2.2.2.1⟩
  rcases layerTrace launch bank e0 (QuerySpan.steps step') with ⟨t,last,cut⟩ | ⟨_,v'',z'',last,c,reveal⟩
  · exact .inl ⟨t,path.trans (trace.trans last),cut⟩
  · exact .inr ⟨v'',z'',path.trans (trace.trans last),c.next,reveal⟩

#print axioms QuerySpan.steps
#print axioms QuerySpan.trans
#print axioms layerTrace
#print axioms paidLowerTrace
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
