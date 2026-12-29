import HT3LiveThirdReturnRegs
import HT3LiveSeekPersistent

/-! Statement and proofs; built by the lead before landing.

After a kept seek step following the third return, the persistent registers are as before the third seek. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdReturn.kept_persistent {m : Mode} {h : Hash} {s v u w y : MachineState} {j : Nat}
    (a : ThirdSeek m h s v) (e : ThirdEntry m h s v u) (b : ThirdReturn m u w j)
    (kept : TopSeek.Kept w y) : ∀ i ∈ HT3.FirstEntry.persistent, y.getReg i = s.getReg i := by
  intro i hi
  exact (kept.first_persistent i hi).trans
    ((ThirdReturn.stack_regs e b i (List.mem_cons_of_mem _ hi)).trans (a.regs i hi))

#print axioms ThirdReturn.kept_persistent
end Alias29.U2752.HT3.Launch
