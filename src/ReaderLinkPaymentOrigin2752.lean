import ReaderLinkLastPayment2752
import ReaderPaidCylinder2752
import SignLogSelectedTrace2752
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

open Alias29.U2752.MaskClasses (row2752)
open Uniform2752.Reuse.Mask (Addr)
variable {A : Addr}
open Uniform2752.Reader.PaidCylinder (callerReads)

def AtCaller (x : Paid) (d w : MachineState) (q : Query) (A : Addr) :=
  ∃ (l : Layer) (u s : MachineState), Chain x d w l u ∧
    Entry x d w l (input x l) u s ∧ q ∈ callerReads x.h l s ∧ A = addr (judgeIndex l) x.p

theorem readCallerHeap (launch : Launch x d w) (entry : Entry x d w l (input x l) u s)
    (chain : Chain x d w l u) (rowQ : row2752 q = some A) (absent : ¬ AtCaller x d w q A)
    (read : recurs image x.h q s) :
    ∃ t, Search x d w l (input x l) u s t ∧ recurs image x.h q t := by
  obtain ⟨t,qs,I,build,shared,tree,top,prev,fresh,allow,left,right⟩ :=
    entry.commonBuild launch x.h
  obtain ⟨a,j,setup,empty,price,ready⟩ := build.setupSeek shared entry.counts
  obtain ⟨cs,room⟩ := ready.caller shared entry.req.pad
  have permit : OffersAt x.p l a := fun _ fr => entry.callbackAllowed (ready.frame.trans fr)
  obtain ⟨tag,rs,v,valid,run,ok,models⟩ := together x.h tree ready.seek cs permit
    (shape_zero l) rfl (links_zero l) .empty zeroArchive
  obtain ⟨b,base⟩ := left.run entry ready models
  obtain ⟨c,chosen⟩ := right.run entry ready models
  have frame := ready.frame.trans run.frame
  have banks := ready.banks.trans run.banks
  obtain ⟨rep,aligned⟩ := matchModels entry (recordBounds x.p l) frame (banks.incoming prev)
    (banks.lower fresh) shared.2.2 ⟨t,qs,build,shared,banks.buffer⟩ tree valid run.result base chosen
  obtain ⟨i,path,trace,cap⟩ := build.path
  obtain ⟨k,searchPath,reads,cost⟩ := run.path
  have limit : 4+i+(j+k) + Retry.allowance x.p l ≤ reportSteps l := by
    have enough := Retry.request_room x.p l
    unfold Retry.allowance
    omega
  refine ⟨v,⟨entry,⟨_,path.trans (setup.trans searchPath),limit⟩,rep,frame,
    (entry.top.move build.retained).extend banks,⟨_,allowJoin allow ok,aligned⟩⟩,?_⟩
  have full := trace.trans (empty.trans reads)
  rw [List.nil_append] at full
  refine throughTrace (path.trans (setup.trans searchPath)) full ?_ read
  intro mem
  have bound : reportSteps l ≤ CYCLE_LIMIT := by cases l <;> decide
  have fits : 4+i+(j+k) ≤ CYCLE_LIMIT := by omega
  exact absent ⟨l,u,s,chain,entry,full.contains fits q mem,(allowJoin allow ok q mem).2 _ rowQ⟩

#print axioms readCallerHeap
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
