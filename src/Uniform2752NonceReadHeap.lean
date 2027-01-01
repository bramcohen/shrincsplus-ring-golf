import Uniform2752NonceReadPay

/-! Keep the physical traces from lowerReturnsOfRecords. See NonceRun2752.md. -/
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

theorem offHeap {qs : List Query} {r : Place} (ok : heapAllowed r l qs)
    (cut : CutCell p zeros q) : q ∉ qs := by
  obtain ⟨j,rfl⟩ := cut
  intro mem
  have bad := (ok _ mem).2 _ (packetRow p zeros j)
  cases l <;> cases bad

theorem readHeap (launch : Launch x d w) (entry : Entry x d w l y u s) :
    ∃ t, Search x d w l y u s t ∧
      ∀ {p : Place} {z : Zeros p} {q : Query}, CutCell p z q →
        recurs image x.h q s → recurs image x.h q t := by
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
  refine ⟨v,⟨entry,⟨_,path.trans (setup.trans searchPath),?_⟩,rep,frame,
    (entry.top.move build.retained).extend banks,⟨_,allowJoin allow ok,aligned⟩⟩,?_⟩
  · have enough := Retry.request_room x.p l
    unfold Retry.allowance
    omega
  · intro p z q cut read
    have built := throughTrace path trace (offHeap allow cut) read
    have beginSearch := throughTrace setup empty (by simp) built
    exact throughTrace searchPath reads (offHeap ok cut) beginSearch

#print axioms offHeap
#print axioms readHeap
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
