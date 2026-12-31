import HT3LaunchCompare2752
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

The first pair agrees with its starting state on every retained bank word. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem FirstPair.bank {m : Mode} {s w : MachineState} (b : FirstPair m s w) :
    ∀ q, Retained.Bank q → w.getMem q = s.getMem q :=
  fun q hq => b.keep q (Nat.le_trans (by decide) hq.1)

#print axioms FirstPair.bank
end Alias29.U2752.HT3.Launch
