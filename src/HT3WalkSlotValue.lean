import SignHT3Divide
import Top2752ScanRep
import Alias29PreBlocks

/-! Statement and proofs; built by the lead before landing.

The two source words of a record that represents a Merkle value decode to a number below the radix. -/
namespace Alias29.U2752.Signer.Scan.HT3
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
set_option autoImplicit false

theorem slot_value_lt {s : MachineState} {a : Word} {md l r tw : Nat} {e : Alias29.U2752.Top.Ent}
    (slot : Alias29.U2752.Top.Mem.Slot s a md e l r tw) (merkle : InMerkle e.v) :
    value (s.getMem a) (s.getMem (a + 8)) < 131 * 2^120 := by
  have bound : e.v.toNat < 131 * 2^120 := merkle
  have eq := Alias29.Images.FieldTree.Pre.node_val merkle
  rw [value, slot.lo, slot.hi]
  omega

#print axioms slot_value_lt
end Alias29.U2752.Signer.Scan.HT3
