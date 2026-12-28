import HT3LiveSiblingPersistent
import HT3LiveExitRegs

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits, a sibling pair state keeps every persistent register of the first entry as it
was before the scan. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SiblingPair.exit_persistent {m : Mode} {u x w : MachineState} {par l r : Word} {base : Word}
    (out : TopTwins.Exit u x 0 base) (b : SiblingPair m x w par l r) :
    ∀ i ∈ FirstEntry.persistent, w.getReg i = u.getReg i := by
  intro i hi
  exact (b.persistent_regs i hi).trans (out.live_regs i (List.mem_cons_of_mem _ hi))

#print axioms SiblingPair.exit_persistent
end Alias29.U2752.HT3.Launch
