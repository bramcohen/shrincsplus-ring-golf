import HT3LaunchDrain2752

/-! Statement and proofs; built by the lead before landing.

After a kept seek step from the drained state, memory still agrees with the earlier state away from the frame word at offset 24. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Drained.down_keep {m : Mode} {s p q y : MachineState} {w : List Word} {j : Nat}
    (d : Drained m s p q w j) (k : TopSeek.Kept q y) :
    ∀ i, i ≠ Frames.addr j + 24 → y.getMem i = p.getMem i :=
  fun i ne => (congrFun k.mem i).trans (d.keep i ne)

#print axioms Drained.down_keep
end Alias29.U2752.HT3.Launch.Group
