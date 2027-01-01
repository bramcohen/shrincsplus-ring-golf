import HT3LiveAdvancedRetained
import HT3LazyTransitionRange

/-! Statement and proofs; built by the lead before landing.

In sign mode, a lazy transition after an advanced state extends a retained range by the steps of both. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Advanced.transition_range {h : Hash} {initial s x z₀ y t f z s₂ : MachineState}
    {i k j n q count p steps blocks : Nat} {a : Draw} {w : List Word}
    (adv : Advanced .sign h s x z₀ y t f i k j)
    (marks : Retained.Range h initial t 0 389340 n)
    (b : Transition .sign h s₂ f z a w q count p steps blocks) :
    Retained.Range h initial z 0 389340 (n+j+steps) :=
  Lazy.transition_range (adv.retained_range marks) b

#print axioms Advanced.transition_range
end Alias29.U2752.HT3.Launch.Group.Lazy
