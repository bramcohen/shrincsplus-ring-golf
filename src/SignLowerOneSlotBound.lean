import LowerLeafFirstMark

/-! Statement and proofs; built by the lead before landing.

The reverse indexed slot of an HT1 mark, for one of the 22 chains and any reveal digit, is below
1134: the last chain ends at the slot 43 * 21 + 42. -/
namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem one_slot_lt {i : Nat} (hi : i < 22) (d : Nat) : slot .ht1 i (42 - d) < 1134 := by
  have w : width .ht1 = 43 := rfl
  unfold slot
  rw [w]
  omega

#print axioms one_slot_lt
end Alias29.U2752.LowerLeaf
