import SignHT3SavedSource
import Top2752ScanRep

/-! Statement and proofs; built by the lead before landing.

A source record that represents a list slot, at a valid source pointer, gives the source label of its value. -/
namespace Alias29.U2752.Signer.Scan.HT3.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
set_option autoImplicit false

theorem SourceLabel.of_slot {s : MachineState} {j md l r tw : ℕ} {e : Alias29.U2752.Top.Ent}
    (valid : SaveTop.Source (SaveTop.source s j))
    (slot : Alias29.U2752.Top.Mem.Slot s (SaveTop.source s j) md e l r tw)
    (merkle : InMerkle e.v) : SourceLabel s j e.v := by
  have bound : e.v.toNat < 131 * 2^120 := merkle
  refine ⟨valid, bound, ?_⟩
  rw [slot.lo, slot.hi]
  exact TopTokens.child_eq (lt_trans bound (by decide))

#print axioms SourceLabel.of_slot
end Alias29.U2752.Signer.Scan.HT3.Opening
