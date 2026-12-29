import SignLogHT3HeapWalk2752
import SignLogHT3HeapReturn2752
import SignLogHT3SliceEntry2752
import SignEntry2752

/-! See SignLogHT3HeapReturnFrame2752 and SignLogHT3LeafSeek2752. -/
namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open SignerLog (image)
open SignerLog.HT3Return (Path topCut top_blocks top_call top_priced)
open Uniform2752.Asked (calls)
open Signer.Scan (chosenPair Chosen)
open Signer.TopTokens (mark)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000

def Arrival (E : MachineState) (sk : SecretKey) (h : Hash) :=
  ∃ L s d, Front E L ∧ Start 0x5808 L (inputLeaves h sk) s ∧
    Path h topCut (Signer.Entry.treeState E) s d (calls h (leaves sk))

variable {E : MachineState} {sk : SecretKey} {h : Hash}
  {p : Alias29.Images.FieldTree.Node × Alias29.Images.FieldTree.Node}

theorem returned_path {post : MachineState → Prop}
    (blocks : HT3.Matched.Blocks image 0x5808) (rc : TopCall.Code image 0x5808)
    (size : image.code.length = 8006) (arrival : Arrival E sk h)
    (price : FixedSegment image h post (Signer.Entry.treeState E) 609051 4408522852)
    (ends : ∀ v, post v → v.pc = 0x1010)
    (ok : evalWithAnswerFn h (root scanFull sk) = some p) :
    ∃ (t : MachineState) (n : ℕ), t.pc = 0x1010 ∧ t.getReg .x10 ≠ 0 ∧ chosenPair t = p ∧
      Chosen E (mark p) t ∧ Front E t ∧ n ≤ 4416094483 ∧
      Path h topCut (Signer.Entry.treeState E) t n (calls h (root scanFull sk)) := by
  obtain ⟨L,s,d,front,seek,path⟩ := arrival
  have sim := walk (top_blocks blocks) (top_call rc) seek
  obtain ⟨t,c,n,out,_,le,run⟩ := top_priced path size sim (fun _ _ _ a _ => a.pc) price ends
  obtain ⟨hit,pair,chosen,kept⟩ := out.success front ok
  rw [calls_root]
  exact ⟨t,n,out.pc,hit,pair,chosen,kept,le,run⟩

#print axioms returned_path
end Alias29.U2752.Top.Mem.SignerHeap
