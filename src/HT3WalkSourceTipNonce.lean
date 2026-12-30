import HT3WalkInListSlot
import HT3WalkTipNonce

/-! Statement and proofs; built by the lead before landing.

If the source record of a tip frame is a whole record of its current list, it is one of the first five slots and its nonce word is the slot index. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem source_tip_nonce {s : MachineState} {j c : Nat} {es : List Alias29.U2752.Top.Ent}
    (inl : InList s j (Alias29.U2752.Signer.SaveTop.source s j))
    (node : Alias29.U2752.Top.Mem.Node s j es Alias29.U2752.Top.Mem.tipLR c) (small : c ≤ 5) :
    ∃ i, i < es.length ∧ Alias29.U2752.Signer.SaveTop.source s j = Alias29.U2752.Top.Mem.slotAt j i ∧
      i < 5 ∧
      (extractWord32 (s.getMem (Alias29.U2752.Signer.SaveTop.source s j + 16)) 0).toNat = i := by
  obtain ⟨i, hi, hp⟩ := inList_slot inl node
  have slot := (node.slots i hi).left
  have room := node.bound
  unfold Alias29.U2752.Top.Mem.half Alias29.U2752.Top.Mem.tipLR at slot
  refine ⟨i, hi, hp, by omega, ?_⟩
  rw [hp]
  omega

#print axioms source_tip_nonce
end Alias29.U2752.SignerLog.HT3Walk
