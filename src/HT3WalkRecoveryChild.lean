import Top2752ScanUseLay
import Top2752Recovery
import SignTopTokens

/-! Statement and proofs; built by the lead before landing.

The two source words of a usable slot decode to the value of the recovered pick at that index. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
set_option autoImplicit false

theorem child_pickH {s : MachineState} {j c : Nat} {lr : Nat → Alias29.U2752.Top.Ent → Nat × Nat}
    (H : Alias29.U2752.Top.Heap)
    (k : Alias29.U2752.Top.Mem.Kid s j (H j).es lr c (H j).use) {i : Nat}
    (hi : i < (H j).use.length) :
    Alias29.U2752.Signer.TopTokens.child
      (s.getMem (Alias29.U2752.Top.Mem.slotAt j ((H j).use.getD i 0)))
      (s.getMem (Alias29.U2752.Top.Mem.slotAt j ((H j).use.getD i 0) + 8)) =
        (Alias29.U2752.Top.pickH H 9 j ((H j).use.getD i 0)).val := by
  have hmem : (H j).use.getD i 0 ∈ (H j).use := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hb : (H j).use.getD i 0 < (H j).es.length := k.idx _ hmem
  have slot := k.node.slots _ hb
  have merkle : InMerkle ((H j).es[(H j).use.getD i 0]).v :=
    k.node.small _ (List.getElem_mem hb)
  have bound : ((H j).es[(H j).use.getD i 0]).v.toNat < 131 * 2^120 := merkle
  rw [Alias29.U2752.Top.pickH_val, Alias29.U2752.Top.atE, List.getD_eq_getElem _ _ hb,
    slot.lo, slot.hi]
  exact Alias29.U2752.Signer.TopTokens.child_eq (lt_trans bound (by decide))

#print axioms child_pickH
end Alias29.U2752.SignerLog.HT3Walk
