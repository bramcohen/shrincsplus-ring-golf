import HT3FirstReturn2752

/-! Statement and proofs; built by the lead before landing.

The first parent keeps the tree index word at 0x2008 that the leaf prologue stored. -/
namespace Alias29.U2752.HT3.FirstEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Parent.tree_word {t u w : MachineState} (p : Parent u w)
    (tree : u.getMem 0x2008 = t.getMem 0xb2008) : w.getMem 0x2008 = t.getMem 0xb2008 :=
  (p.keep 0x2008 (by decide) (by decide)).trans tree

#print axioms Parent.tree_word
end Alias29.U2752.HT3.FirstEntry
