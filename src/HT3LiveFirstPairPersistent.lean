import HT3LiveSiblingExitPersistent

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits, a sibling pair state keeps every persistent register of the first entry as it was
before the earlier state, when the scan's start state did. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SiblingPair.first_pair_persistent {m : Mode} {s u x w : MachineState} {par l r : Word} {base : Word}
    (out : TopTwins.Exit u x 0 base) (b : SiblingPair m x w par l r)
    (prior : ∀ i ∈ HT3.FirstEntry.persistent, u.getReg i = s.getReg i) :
    ∀ i ∈ HT3.FirstEntry.persistent, w.getReg i = s.getReg i := by
  intro i hi
  exact (b.exit_persistent out i hi).trans (prior i hi)

#print axioms SiblingPair.first_pair_persistent
end Alias29.U2752.HT3.Launch
