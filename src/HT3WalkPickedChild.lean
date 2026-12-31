import Top2752ScanRep
import SignTopTokens

/-! Statement and proofs; built by the lead before landing.

The node decoded from the two source words of a represented slot is the value of the picked tree at that index. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
set_option autoImplicit false

theorem child_pick {s : MachineState} {j i c : Nat} {st : Alias29.U2752.Top.St}
    {lr : Nat → Alias29.U2752.Top.Ent → Nat × Nat} (S : Alias29.U2752.Top.Shape)
    (node : Alias29.U2752.Top.Mem.Node s j st.es lr c) (h : i < st.es.length) :
    Alias29.U2752.Signer.TopTokens.child (s.getMem (Alias29.U2752.Top.Mem.slotAt j i))
      (s.getMem (Alias29.U2752.Top.Mem.slotAt j i + 8)) =
        (Alias29.U2752.Top.pick S st i).val := by
  have slot := node.slots i h
  have merkle : InMerkle st.es[i].v := node.small _ (List.getElem_mem h)
  have bound : st.es[i].v.toNat < 131 * 2^120 := merkle
  rw [Alias29.U2752.Top.pick_val, Alias29.U2752.Top.St.at', List.getD_eq_getElem _ _ h,
    slot.lo, slot.hi]
  exact Alias29.U2752.Signer.TopTokens.child_eq (lt_trans bound (by decide))

#print axioms child_pick
end Alias29.U2752.SignerLog.HT3Walk
