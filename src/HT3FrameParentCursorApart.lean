import HT3FrameInstall2752

/-! Statement and proofs; built by the lead before landing.

For a frame of index at least 2, the cursor word of its parent frame is a different address from the step
word of the frame itself. -/
namespace Alias29.U2752.HT3.Frames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem parent_cursor_apart {j : Nat} (h2 : 2 ≤ j) (hj : j < 824) :
    addr (j/2) + 8 ≠ addr j + 24 := by
  intro eq
  have e := congrArg BitVec.toNat eq
  have n8 : (8 : Word).toNat = 8 := rfl
  have n24 : (24 : Word).toNat = 24 := rfl
  have a := addr_nat (j := j) (by omega)
  have b := addr_nat (j := j/2) (by omega)
  rw [BitVec.toNat_add_of_lt (by omega),BitVec.toNat_add_of_lt (by omega),n8,n24,a,b] at e
  omega

#print axioms parent_cursor_apart
end Alias29.U2752.HT3.Frames
