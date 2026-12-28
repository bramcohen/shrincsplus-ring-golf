import SignPathDispatch
import LowerLeafFirstMark

/-! Statement and proofs; built by the lead before landing.

The selected mark of the first lower chain, counted down from the last mark of the chain, is the
address of the reverse indexed mark of the HT1 layer: the bank of the chain is the mark base of HT1
and the width of the chain is the width of an HT1 row. -/
namespace Alias29.U2752.Signer.Scan.Reveal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem lower_one_source (s : MachineState) (i : Nat) :
    Lower.source .one s i =
      LowerLeaf.markAddr .ht1 (LowerLeaf.slot .ht1 i (42 - (digit s i).toNat)) := by
  simp only [Lower.source, atN, LowerLeaf.markAddr, LowerLeaf.slot, Lower.bank, Lower.width,
    LowerLeaf.width, LowerLeaf.layer]

#print axioms lower_one_source
end Alias29.U2752.Signer.Scan.Reveal
