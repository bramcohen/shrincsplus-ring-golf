import HT3LaunchUp2752
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

The zeroing step after the first insertion keeps every retained bank word of the starting state. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem FirstInsertion.ascent_bank {m : Mode} {h : Hash} {s u v : MachineState}
    (r : FirstInsertion m h s u) (back : TopSeek.AfterZero (Frames.addr 128) u v) :
    ∀ q, Retained.Bank q → v.getMem q = s.getMem q := by
  intro q bank
  refine (back.keep q ?_).trans (r.marks q bank)
  intro h
  subst h
  exact absurd bank (by unfold Retained.Bank; decide +kernel)

#print axioms FirstInsertion.ascent_bank
end Alias29.U2752.HT3.Launch
