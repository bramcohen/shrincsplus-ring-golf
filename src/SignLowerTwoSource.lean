import SignReveal
import LowerLeafFirstMark

/-! Statement and proofs; built by the lead before landing.

The selected mark of the second lower chain, counted down from the last mark of the chain, is the
address of the reverse indexed mark of the HT2 layer: the bank of the chain is the mark base of HT2
and the width of the chain is the width of an HT2 row. -/
namespace Alias29.U2752.Signer.Scan.Reveal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem lower_two_source (s : MachineState) (i : Nat) :
    Lower.source .two s i =
      LowerLeaf.markAddr .ht2 (LowerLeaf.slot .ht2 i (53 - (digit s i).toNat)) := by
  simp only [Lower.source, atN, LowerLeaf.markAddr, LowerLeaf.slot, Lower.bank, Lower.width,
    LowerLeaf.width, LowerLeaf.layer]
  congr 1
  omega

#print axioms lower_two_source
end Alias29.U2752.Signer.Scan.Reveal
