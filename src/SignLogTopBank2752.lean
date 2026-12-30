import HT3Coeff2752
import HT3DiscloseRecords
import SignOwnerFields
import SignPathDispatch
import LeafRetainedReveal

/-! The split bank is bounded at all HT3 leaf outputs, before any leaf is selected. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {s t : MachineState} {sk : SecretKey} {h : Hash}

def TopBank (s : MachineState) : Prop :=
  ∀ k, k < 389340 → (OwnerCodec.bytes (Alias29.U2752.Retained.read s k)).toNat < 2^121 * 131

theorem TopBank.move (b : TopBank s) (kept : Alias29.U2752.Retained.Kept s t) : TopBank t := by
  intro k hk
  rw [kept k hk]
  exact b k hk

theorem TopBank.marks (b : TopBank s) (leaf : (s.getMem 0x1100).toNat < 412)
    (j : ℕ) (hj : j < Attached.count .ht2) :
    (OwnerCodec.bytes (Attached.markValue .ht2 s j)).toNat < 2^121 * 131 := by
  exact b (Reveal.Top.mark (s.getMem 0x1100).toNat j s)
    (Reveal.Top.mark_bounds (s := s) leaf hj).2.2

theorem topSlot {k : ℕ} (hk : k < 389340) :
    ∃ f j d, f < 412 ∧ j < 22 ∧ d < Top.width j ∧ LeafMark.index f j d = k := by
  by_cases short : k % 945 < 42
  · refine ⟨k/945,0,k%945,by omega,by decide,short,?_⟩
    unfold LeafMark.index
    omega
  · refine ⟨k/945,1+(k%945-42)/43,(k%945-42)%43,by omega,by omega,?_,?_⟩
    · rw [Top.width,if_neg (by omega)]
      omega
    · unfold LeafMark.index
      omega

theorem topBankOfBuilt (a : HT3Coeff.Built h sk s t) : TopBank t := by
  intro k hk
  obtain ⟨f,j,d,hf,hj,hd,rfl⟩ := topSlot hk
  have stored := (a.outputs f hf).bank j hj d hd
  rw [HT3Disclose.stored_iff.mp stored]
  rw [show ∀ x, (OwnerCodec.bytes (HT3Disclose.record x)).toNat = x.toNat from HT3Disclose.joined]
  obtain ⟨len,shape⟩ := Top.leaves_shape h sk
  have lt : f < (evalWithAnswerFn h (Top.leaves sk)).length := by rw [len]; exact hf
  rw [List.getD_eq_getElem _ _ lt]
  obtain ⟨size,small⟩ := (shape _ (List.getElem_mem lt)).2 j hj
  rw [← size] at hd
  rw [List.getD_eq_getElem _ _ hd,Nat.mul_comm (2^121) 131]
  exact small _ (List.getElem_mem hd)

#print axioms TopBank.move
#print axioms TopBank.marks
#print axioms topSlot
#print axioms topBankOfBuilt
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
