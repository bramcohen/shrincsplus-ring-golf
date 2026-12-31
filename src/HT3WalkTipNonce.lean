import Top2752ScanRep
import SignSaveTop

/-! Statement and proofs; built by the lead before landing.

A tip row of a represented frame holds at most five records, so the nonce word at its source record is below five. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem tip_source_nonce {s : MachineState} {j i c : Nat} {es : List Alias29.U2752.Top.Ent}
    (node : Alias29.U2752.Top.Mem.Node s j es Alias29.U2752.Top.Mem.tipLR c) (small : c ≤ 5)
    (h : i < es.length)
    (at_j : Alias29.U2752.Signer.SaveTop.source s j = Alias29.U2752.Top.Mem.slotAt j i) :
    (extractWord32 (s.getMem (Alias29.U2752.Signer.SaveTop.source s j + 16)) 0).toNat < 5 := by
  have slot := (node.slots i h).left
  have room := node.bound
  unfold Alias29.U2752.Top.Mem.half Alias29.U2752.Top.Mem.tipLR at slot
  rw [at_j]
  omega

#print axioms tip_source_nonce
end Alias29.U2752.SignerLog.HT3Walk
