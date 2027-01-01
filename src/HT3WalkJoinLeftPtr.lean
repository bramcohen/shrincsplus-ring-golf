import SignLogHT3WalkRecords2752
import Top2752ScanRep

/-! Statement and proofs; built by the lead before landing.

The left pointer stored in a joined record decodes to the slot its represented left index names. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem join_left_ptr {s : MachineState} {j i c : Nat} {es : List Alias29.U2752.Top.Ent}
    (node : Alias29.U2752.Top.Mem.Node s j es (Alias29.U2752.Top.Mem.joinLR j) c)
    (h : i < es.length) :
    Alias29.U2752.Signer.SaveTop.ptr (s.getMem (Alias29.U2752.Top.Mem.slotAt j i + 16)) 0 =
      Alias29.U2752.Top.Mem.slotAt (2*j) (es[i]'h).li := by
  have slot := (node.slots i h).left
  apply BitVec.eq_of_toNat_eq
  unfold Alias29.U2752.Top.Mem.half Alias29.U2752.Top.Mem.joinLR at slot
  rw [Alias29.U2752.Signer.SaveTop.ptr, BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide)]
  exact slot

#print axioms join_left_ptr
end Alias29.U2752.SignerLog.HT3Walk
