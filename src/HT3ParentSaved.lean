import HT3FirstReturn2752

/-! Statement and proofs; built by the lead before landing.

The first parent keeps the control word 0xb2008 that the leaf return saved. -/
namespace Alias29.U2752.HT3.FirstEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Parent.saved_word {t u w : MachineState} (parent : Parent u w)
    (saved : u.getMem 0xb2008 = t.getMem 0xb2008) : w.getMem 0xb2008 = t.getMem 0xb2008 :=
  (parent.keep 0xb2008 (by decide) (by decide)).trans saved

#print axioms Parent.saved_word
end Alias29.U2752.HT3.FirstEntry
