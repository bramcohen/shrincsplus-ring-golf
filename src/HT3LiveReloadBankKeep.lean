import HT3LaunchReload2752
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

The reload state agrees with its starting state on every retained bank word. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Reload.bank_keep {m : Mode} {s z y : MachineState} (b : Reload m s z y) :
    ∀ q, Retained.Bank q → y.getMem q = z.getMem q := by
  intro q bank
  refine b.keep q ?_ ?_
  · intro h
    subst h
    exact absurd bank (by unfold Retained.Bank; decide +kernel)
  · intro h
    subst h
    exact absurd bank (by unfold Retained.Bank; decide +kernel)

#print axioms Reload.bank_keep
end Alias29.U2752.HT3.Launch.Group
