import R3uEntry2752

/-! See R3uEntry2752.md. -/
noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752
open Alias29.U2752.Signer.Scan.Attached (Layer resultPC)
open Alias29.U2752.Signer.Scan.Attached.Route (Request)
open Alias29.U2752.SignerLog.Scan (lowerRow)
open Alias29.U2752.SignerLog.Scan.TargetStages (rowIndex missPC)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix)
open Alias29.U2752.LogHeap.Logical (Source source)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber PaidMiss)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (addr upperDigits)
open Uniform2752.GiveUp.LogRows.Orders.UpperModel (index)
open Uniform2752.CountScreen (newCT)
variable {l : Layer} {p y : Place} {h : Hash}
  {old decoded o s v w u : MachineState} {n k m : ℕ}

open SignerLog.Scan.TargetStages (readTarget successPC)
open SignerLog.Scan.TargetStages.Issue (treeRun)
open SignerLog.Scan.TargetStages.Retry.A5 (Entry Launch TaggedLeaf)
variable {D : Finset Query}

/-- The record producer keeps actual calls only. The top stage parameter is a dummy. -/
def paidVisit (p : Place) (l : Layer) (t : Tri (layerNumber l).val)
    (c : Fin (newCT (layerNumber l).succ.val))
    (block : Cell D (addr (index (layerNumber l)).val p) → Ans) : Prop :=
  ∃ (x : SignerLog.Scan.TargetStages.Retry.A5.Paid) (d w u o : MachineState) (target : ℕ),
    Launch x d w ∧ Entry x d w l target u o ∧
    fullBlock block x.h ∧ addr (rowIndex l).val x.p = addr (rowIndex l).val p ∧
    readTarget o = c.val ∧ TaggedLeaf x.h l o t ∧ (treeRun x.h u l).1.pc ≠ successPC l

theorem recorded_of_visit {t : Tri (layerNumber l).val}
    {c : Fin (newCT (layerNumber l).succ.val)}
    {block : Cell D (addr (index (layerNumber l)).val p) → Ans}
    (visit : paidVisit p l t c block) : recordedZero p l t c block := by
  obtain ⟨x,d,w,u,o,target,launch,entry,all,same,carry,tag,bad⟩ := visit
  obtain ⟨r,i,path,pc,zero⟩ := entry.zero_report launch bad
  obtain ⟨v,qs,build,stored⟩ := entry.tagged_builder tag
  exact recorded_cut all same entry.req entry.counts carry build stored path pc zero

structure PaidVisits (C : Calls D) : Prop where
  top : ∀ d t c v, (C.ht2 d).zero t c v → paidVisit (D := D) (0,0,0,d) .ht2 t c v
  suffix : ∀ s t c v, (C.ht1 s).zero t c v → paidVisit (D := D) (0,0,s) .ht1 t c v
  branch : ∀ b t c v, (C.ht0 b).zero t c v → paidVisit (D := D) (0,b) .ht0 t c v

theorem PaidVisits.records {C : Calls D} (runs : PaidVisits C) : RecordedZeros C where
  top d t c v zero := recorded_of_visit (runs.top d t c v zero)
  suffix s t c v zero := recorded_of_visit (runs.suffix s t c v zero)
  branch b t c v zero := recorded_of_visit (runs.branch b t c v zero)

#print axioms recorded_of_visit
#print axioms PaidVisits.records
end Uniform2752.Reuse.Mask.LogRows
end
