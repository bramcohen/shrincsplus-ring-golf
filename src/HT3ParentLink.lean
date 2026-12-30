import HT3FirstReturn2752

/-! Statement and proofs; built by the lead before landing.

The first parent keeps the saved link word at 0xb2000 of the state before the record store. -/
namespace Alias29.U2752.HT3.FirstEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Parent.link_start {t u w : MachineState} {a : BitVec 256} (store : Stored t u a)
    (p : Parent u w) : w.getMem 0xb2000 = t.getMem 0xb2000 :=
  (p.keep 0xb2000 (by decide) (by decide)).trans store.link

#print axioms Parent.link_start
end Alias29.U2752.HT3.FirstEntry
