import HT3LiveMatchedScanTree
import HT3LiveSavedTree

/-! Statement and proofs; built by the lead before landing.

A matched insertion leaves the tree word at 0x2008 as it was before it. -/
namespace Alias29.U2752.HT3.Matched
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Inserted.tree_eq {b : Word} {t u : MachineState} {a : BitVec 256} {n p : Nat}
    (table : Table t n p) (out : Inserted b t u a n p) : u.getMem 0x2008 = t.getMem 0x2008 := by
  obtain ⟨v,fresh,done⟩ := out.scan
  exact (fresh.scan_tree table done).trans (fresh.saved.tree_eq table.space)

#print axioms Inserted.tree_eq
end Alias29.U2752.HT3.Matched
