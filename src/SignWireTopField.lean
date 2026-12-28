import Wire2752Sig

/-! Statement and proofs; built by the lead before landing.

In the list of the 180 wire fields of a signature, the field 139 is the top quotient: the salt, the
guard, the 131 marks, the last tip, the four leaf nonces and the ring nonce come first. -/
namespace Alias29.U2752.Wire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem fields_top {k : Fin 4} (sig : Sig2752 k) : (fields sig)[139]? = some sig.top.val := by
  unfold fields
  first
  | (rw [show (139 : Nat) = 137 + 1 + 1 from rfl, List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp), List.length_ofFn,
      show 137 - 131 = 5 + 1 from rfl, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp), List.length_ofFn,
      show 5 - 4 = 0 + 1 from rfl, List.getElem?_cons_succ, List.getElem?_cons_zero])
  | (simp [List.getElem?_append_right])

#print axioms fields_top
end Alias29.U2752.Wire
