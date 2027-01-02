import SignLogA5Returns2752
import SignLogMatchedReturns2752

/-! The hash on the row may differ from that of the history.
See SignLogA5Projected2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Attached.Route (Report)
open Attached.Route.LowerCall (Preserved)
open Alias29.U2752.LogHeap.Logical.Traverse (heapAllowed)
open Issue (Prefix TracePrefix)
open Alias29.U2752.LogHeap.Logical.Traverse (HeapRows)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

def LowerReturns (x : Paid) (d w : MachineState) (l : Layer) (y : ℕ)
    (u s : MachineState) : Prop :=
  Launch x d w → Entry x d w l y u s → ∀ f : Hash,
    ∃ t i qs, Prefix image f (stop l) s t i ∧ TracePrefix f (stop l) s t i qs ∧
      i + Retry.allowance x.p l ≤ reportSteps l ∧
      Report retryExtra x.p l s t ∧ Attached.Route.LowerCall.Preserved s t ∧ BankFrom x.old t ∧
      heapAllowed x.p l qs ∧ AlignedAt f x l y s t qs

/-- Separate the builder calls and the genuinely row-labelled tree/offer calls. -/
def LowerPacketSplit (x : Paid) (l : Layer) (s : MachineState) (f : Hash) (qs : List Query) : Prop :=
  ∃ (t : MachineState) (pre search : List Query),
    qs = pre ++ search ∧ Builder f l s t pre ∧ (∀ q ∈ pre, common q) ∧ HeapRows x.p l search

def LowerReturnsClassified (x : Paid) (d w : MachineState) (l : Layer) (y : ℕ)
    (u s : MachineState) : Prop :=
  Launch x d w → Entry x d w l y u s → ∀ f : Hash,
    ∃ t i qs, Prefix image f (stop l) s t i ∧ TracePrefix f (stop l) s t i qs ∧
      i + Retry.allowance x.p l ≤ reportSteps l ∧
      Report retryExtra x.p l s t ∧ Attached.Route.LowerCall.Preserved s t ∧ BankFrom x.old t ∧
      heapAllowed x.p l qs ∧ AlignedAt f x l y s t qs ∧ LowerPacketSplit x l s f qs

theorem LowerReturnsClassified.project {x : Paid} {d w u s : MachineState} {l : Layer} {y : ℕ}
    (run : LowerReturnsClassified x d w l y u s) : LowerReturns x d w l y u s := by
  intro launch entry f
  obtain ⟨t,i,qs,path,reads,cap,report,frame,bank,allowed,aligned,_⟩ := run launch entry f
  exact ⟨t,i,qs,path,reads,cap,report,frame,bank,allowed,aligned⟩

variable {x : Paid} {d w u s : MachineState} {l : Layer} {y : ℕ}

theorem reportsAtHash (out : LowerReturns x d w l y u s)
    (launch : Launch x d w) (entry : Entry x d w l y u s) (f : Hash) :
    Reports f x.v s l y x.p (baseAt x.p l) (chosenAt x.p l) (reportSteps l) := by
  obtain ⟨t,i,qs,path,_,cost,rep,_,_,_,both⟩ := out launch entry f
  apply reports_of_matched entry.req path rep cost
  rcases both with ⟨zero,b,j,pre,_,pc,status,cap⟩ | ⟨one,b,c,a,g,left,right,cells,_⟩
  · exact .inl ⟨zero,b,j,pre,pc,status,cap⟩
  · exact .inr ⟨one,b,c,a,g,qs,qs,left,right,fun _ h => h,cells⟩

theorem LowerReturns.product (out : LowerReturns x d w l y u s)
    (launch : Launch x d w) (entry : Entry x d w l y u s) : ProductAt x l y s := by
  obtain ⟨t,i,qs,path,reads,cost,rep,keep,top,allowed,both⟩ := out launch entry x.h
  exact productOfReturns entry path reads cost rep keep top allowed both

#print axioms reportsAtHash
#print axioms LowerReturns.product
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
