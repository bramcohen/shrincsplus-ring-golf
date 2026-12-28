import LowerLeafFirstMark

/-! Statement and proofs; built by the lead before landing.

The reverse indexed slot of an HT2 mark, for one of the 21 chains and any reveal digit, is below
1134, the number of marks of the HT2 layer: the last chain ends at the slot 54 * 20 + 53. -/
namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem two_slot_lt {i : Nat} (hi : i < 21) (d : Nat) : slot .ht2 i (53 - d) < 1134 := by
  have w : width .ht2 = 54 := rfl
  unfold slot
  rw [w]
  omega

#print axioms two_slot_lt
end Alias29.U2752.LowerLeaf
