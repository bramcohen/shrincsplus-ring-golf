import SignLogHT3WalkRecords2752
import Top2752ScanRep

/-! Statement and proofs; built by the lead before landing.

The right source pointer of a joined record is the slot its represented right index names. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem source_right_slot {s : MachineState} {j i c : Nat} {es : List Alias29.U2752.Top.Ent}
    (lo : 2 ≤ j) (hi : j < 412)
    (node : Alias29.U2752.Top.Mem.Node s j es (Alias29.U2752.Top.Mem.joinLR j) c)
    (h : i < es.length)
    (at_j : Alias29.U2752.Signer.SaveTop.source s j = Alias29.U2752.Top.Mem.slotAt j i) :
    Alias29.U2752.Signer.SaveTop.source s (2*j+1) =
      Alias29.U2752.Top.Mem.slotAt (2*j+1) (es[i]'h).ri := by
  have slot := (node.slots i h).right
  rw [Alias29.U2752.Signer.SaveTop.source, if_neg (by omega),
    show (2*j+1)/2 = j by omega, show (2*j+1)%2 = 1 by omega, at_j]
  apply BitVec.eq_of_toNat_eq
  unfold Alias29.U2752.Top.Mem.half Alias29.U2752.Top.Mem.joinLR at slot
  rw [Alias29.U2752.Signer.SaveTop.ptr, BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide)]
  exact slot

#print axioms source_right_slot
end Alias29.U2752.SignerLog.HT3Walk
