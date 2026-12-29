import HT3LaunchLeftCompare2752
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

The compare of the left partner keeps the retained bank when the frame word is below the stack. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem LeftCompared.bank {m : Mode} {u v : MachineState} {j : Nat} {d r : Word}
    (c : LeftCompared m u v j d r) (hb : (Frames.addr j + 24).toNat < 0x830000) :
    ∀ q, Retained.Bank q → v.getMem q = u.getMem q := by
  intro q bank
  apply c.keep q
  rintro rfl
  exact absurd bank.1 (by omega)

#print axioms LeftCompared.bank
end Alias29.U2752.HT3.Launch.Group
