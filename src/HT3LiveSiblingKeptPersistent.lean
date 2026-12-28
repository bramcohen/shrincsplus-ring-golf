import HT3LiveSeekPersistent
import HT3LiveSiblingPersistent

/-! Statement and proofs; built by the lead before landing.

A sibling pair state after a kept seek step keeps every persistent register of the first entry as it was before the step. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SiblingPair.kept_persistent {m : Mode} {x y w : MachineState} {par l r : Word}
    (kept : TopSeek.Kept x y) (b : SiblingPair m y w par l r) :
    ∀ i ∈ FirstEntry.persistent, w.getReg i = x.getReg i :=
  fun i hi => (b.persistent_regs i hi).trans (kept.first_persistent i hi)

#print axioms SiblingPair.kept_persistent
end Alias29.U2752.HT3.Launch
