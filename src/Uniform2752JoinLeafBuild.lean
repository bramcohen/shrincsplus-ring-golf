import LowerLeafBridge

/-! The join recipe uses the same leaf builder and execution cuts as the
lower signer. Its input tree word survives the call. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false

theorem Loaded.tree {l : Layer} {q : Hash} {s u : MachineState}
    (out : Loaded l q s u) : u.getMem 0xb2008 = s.getReg .x11 := by
  obtain ⟨a,_,_,enter,_,_,built⟩ := out
  exact (built.fixed 0xb2008 (by unfold LowerLeaf.All.Protected; decide)).trans enter.index

#print axioms Loaded.tree
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
