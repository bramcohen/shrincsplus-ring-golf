import SignLogRetainedReach2752
import LowerLeafVisit
import SignLogA5Triples2752
import SignLogA5Packets2752
import SignLogHeapOppTip2752

/-! See SignLogRetainedResume2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.LogHeap.Logical (Inputs Heap Links RootHit View)
open Alias29.U2752.LogHeap.Logical.Traverse (Archive treeNumber)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Uniform2752.Digest (Place)
set_option autoImplicit false

def ArchiveAt (h : Hash) (p : Place) (l : Layer) (s t : MachineState) : Prop :=
  ∃ (I : Inputs) (G : Heap) (st : MachineState) (calls : List Query),
    Builder h l s st calls ∧ Shared l I st ∧ (∀ m, LowerLeaf.All.Buffer m st t) ∧ I.tree.toNat = treeNumber p l ∧
    Archive l I h G ∧ Links l G ∧ ∃ v, RootHit l I G v ∧ View v t

#print axioms ArchiveAt
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
