import ReaderLinkPaymentOrigin2752
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Attached (Layer lower)
open Alias29.U2752.LogHeap.Logical (shape_zero links_zero)
open Alias29.U2752.LogHeap.Logical.Traverse (OffersAt together allowJoin heapAllowed zeroArchive judgeIndex)
open Uniform2752.Reader.PM (CutCell Zeros packetRow)
open Uniform2752.Digest (Place)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce (recurs throughTrace)
open Issue (Prefix TracePrefix treeRun)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
noncomputable section
variable {x : Paid} {d w u s t : MachineState} {l : Layer} {y : ℕ}
    {p : Place} {zeros : Zeros p} {q : Query}
open SignerLog.CapIssue (Arrived)

open Alias29.U2752.MaskClasses (row2752)
open Uniform2752.Reuse.Mask (Addr)
variable {A : Addr}


theorem callerLayer (launch : Launch x d w) (rowQ : row2752 q = some A) (absent : ¬ AtCaller x d w q A)
    (chain : Chain x d w l u) (entry : Entry x d w l (input x l) u s)
    (read : recurs image x.h q s) :
    (∃ t, Zero x d w l t ∧ recurs image x.h q t) ∨
    ∃ t v z, HandedAt x d w l (input x l) u s t (result x l).2.2 v z ∧
      recurs image x.h q v ∧ recurs image x.h q z := by
  obtain ⟨t,r,rt⟩ := readCallerHeap launch entry chain rowQ absent read
  by_cases hit : (result x l).2.1 = true
  · obtain ⟨z,a,rv,rz⟩ := r.readCarry rt hit
    exact .inr ⟨t,_,z,a,rv,rz⟩
  · exact .inl ⟨t,⟨u,s,chain,r,r.compare.2 (mt (flag x l).mpr hit)⟩,rt⟩

theorem callerChain (launch : Launch x d w) (arr : Arrived x.t x.h w)
    (rowQ : row2752 q = some A) (absent : ¬ AtCaller x d w q A) (read : recurs image x.h q w) :
    (∃ l t, Zero x d w l t ∧ recurs image x.h q t) ∨
    ∃ v z, RingCut x d w v ∧ recurs image x.h q v ∧ recurs image x.h q z ∧
      Prefix image x.h Issue.ownerStop v z (Attached.revealSteps .ht0 + Attached.advanceCost .ht0) := by
  have c2 : Chain x d w .ht2 w := .top arr
  have e2 : Entry x d w .ht2 (input x .ht2) w w :=
    ⟨⟨launch.bank,((BankFrame.attached launch.hit).trans (.of_path launch.frame)).kept⟩,
      launch.bank,rfl,launch.request,launch.counts,⟨0,Prefix.refl,by decide⟩,
      ⟨fun _ _ => rfl,fun _ _ => rfl⟩,.inl ⟨rfl,rfl⟩⟩
  rcases callerLayer launch rowQ absent c2 e2 read with ⟨t,bad,rt⟩|⟨_,v,z,a,_,rz⟩
  · exact .inl ⟨.ht2,t,bad,rt⟩
  have c1 := Chain.mid c2 a
  have m := a.step
  have e1 : Entry x d w .ht1 (input x .ht1) v z :=
    ⟨(banksOfStep m).1,(banksOfStep m).2,⟨_,v,m⟩,m.2.2.2.2.1,m.2.2.2.2.2.2.1,
      ⟨567,m.2.2.1,by decide⟩,m.2.2.2.1,.inr m.2.2.2.2.2.1⟩
  rcases callerLayer launch rowQ absent c1 e1 rz with ⟨t,bad,rt⟩|⟨_,v',z',b,_,rz'⟩
  · exact .inl ⟨.ht1,t,bad,rt⟩
  have c0 := Chain.low c1 b
  have n := b.step
  have e0 : Entry x d w .ht0 (input x .ht0) v' z' :=
    ⟨(banksOfStep n).1,(banksOfStep n).2,⟨_,v,z,_,v',m,n⟩,n.2.2.2.2.1,n.2.2.2.2.2.2.1,
      ⟨346,n.2.2.1,by decide⟩,n.2.2.2.1,.inr n.2.2.2.2.2.1⟩
  rcases callerLayer launch rowQ absent c0 e0 rz' with ⟨t,bad,rt⟩|⟨t,u,s,c,ru,rs⟩
  · exact .inl ⟨.ht0,t,bad,rt⟩
  exact .inr ⟨u,s,⟨v',z',t,s,c0,c⟩,ru,rs,c.step.2.2.1⟩

#print axioms callerLayer
#print axioms callerChain
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
