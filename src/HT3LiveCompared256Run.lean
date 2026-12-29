import HT3LiveRefilledRun
import HT3LaunchRefillCompare2752
import LeafAllChain

/-! Statement and proofs; built by the lead before landing.

The compare at frame 256 runs in 207 plus the scan steps, with one HASH block. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Compared256.run_cost {m : Mode} {h : Hash} {s z y t : MachineState} {k : Nat}
    (b : Compared256 m h s z y t k) : Runs m h z t (207+k) (354+k) 1 :=
  LeafAll.price_eq (LeafAll.join b.source.run (LeafAll.steps b.run)) (by omega) (by omega) rfl

#print axioms Compared256.run_cost
end Alias29.U2752.HT3.Launch.Group
