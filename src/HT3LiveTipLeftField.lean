import HT3LiveTipLeft
import HT3LaunchLiveDescent2752

/-! Statement and proofs; built by the lead before landing.

While seeking at a tip row whose left word is still untouched, the register-relative left field is zero. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {s u y : MachineState} {w : List Word} {j : Nat} {d : Word}

theorem seeking_tip_left (a : Seeking m s u w j) (tip : tipAt w j d) (fields : Frames.Fields j y)
    (mem : ∀ q, untouched w q → u.getMem q = y.getMem q) :
    TopSeek.field u 16 = 0 := by
  obtain ⟨base, lo, _, _, _⟩ := tip
  rw [TopSeek.field, a.frame]
  exact live_tip_left fields lo base.2.1 mem base.2.2.2.1

#print axioms seeking_tip_left
end Alias29.U2752.HT3.Launch.Group
