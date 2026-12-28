import HT3LiveSecondPairNodeSpan
import HT3LiveSecondPairLeftSpan
import HT3LiveSecondPairRightSpan

/-! Statement and proofs; built by the lead before landing.

A second pair state with the hash ports and a frame register different from the root register is ready for
the pair hash. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.ready_of_ports {m : Mode} {h : Hash} {s v t : MachineState} (b : SecondPair m h s v t)
    (ports : TopHash.Ports t) (nonroot : t.getReg .x4 ≠ t.getReg .x6) : TopHash.PairReady t :=
  ⟨ports,nonroot,b.node_span,b.left_span,b.right_span⟩

#print axioms SecondPair.ready_of_ports
end Alias29.U2752.HT3.Launch
