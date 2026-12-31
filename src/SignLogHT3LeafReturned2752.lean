import SignLogHT3LeafEntry2752
import SignLogMatchedBlocks
import SignLogIndexedBootReturned2752

/-! See SignLogHT3HeapReturnFrame2752 and SignLogHT3LeafSeek2752. -/
namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open Top.Mem.SignerHeap (Front signer_seek returned_path)
open Signer.Scan (Chosen)
open Signer.TopTokens (mark)
open SignerLog (image sub matched_blocks top_call_code code_length)
open SignerLog.Log (LOG)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000

variable {sk : SecretKey} {m : Message} {h : Hash} {p : Node × Node} {tree : MachineState}

theorem top_of_front (pc : tree.pc = 0x1010)
    (chosen : Chosen (tailEntry sk m) (mark p) tree)
    (front : Front (tailEntry sk m) tree) :
    TopBack (tailEntry sk m) tree (mark p) tree ∧ BootSpan (tailEntry sk m) tree := by
  have base : dataBase (sub.image .sign) = 0xff6000 := SignerLog.base_eq
  have len : (sub.image .sign).data.length = 40960 := Signer.data_length
  have zero : (tailEntry sk m).getMem LOG = 0 :=
    ShrincsGolfCandidate.S2795.Machine.Base.initialState_sign_getMem_zero sub (sk,m) LOG rfl rfl
      (by decide) (by rw [base]; decide) (by rw [base,len]; decide)
  refine ⟨⟨pc,fun _ => ⟨rfl,chosen,(front LOG (by decide)).trans zero,?_⟩⟩,?_⟩
  · rintro q (rfl|rfl) <;> apply front <;> decide
  · intro q lo hi
    exact front q (by omega)

theorem returned_of_price {post : MachineState → Prop}
    (price : FixedSegment image h post (Signer.Entry.treeState (tailEntry sk m)) 609051 4408522852)
    (ends : ∀ v, post v → v.pc = 0x1010)
    (ok : evalWithAnswerFn h (root scanFull sk) = some p) :
    ∃ tree, Returned sk m h p tree := by
  obtain ⟨t,n,pc,hit,pair,chosen,front,le,path⟩ :=
    returned_path matched_blocks top_call_code code_length
      (signer_seek sk m h).arrival price ends ok
  obtain ⟨back,span⟩ := top_of_front (sk := sk) (m := m) (p := p) pc chosen front
  exact ⟨t,Returned.of_top_back back hit pair span le path.observed path.trace⟩

#print axioms top_of_front
#print axioms returned_of_price
end Alias29.U2752.LogCap.BootProof
