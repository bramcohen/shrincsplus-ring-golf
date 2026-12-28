import HT3LiveTwinOfferedRead
import HT3LaunchAppend2752

/-! Statement and proofs; built by the lead before landing.

After the twin scan of an offered tip, memory is as it was before the offer at every address at least
thirty-two bytes above the record. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode)
set_option autoImplicit false

theorem Offered.exit_above {m : Mode} {h : Hash} {u v y : MachineState} {j n : Nat} {a d base : Word}
    (b : Offered m h u v j a d n) (out : TopTwins.Exit v y n base) (q : Word)
    (hq : d.toNat + 32 ≤ q.toNat) : y.getMem q = u.getMem q := by
  have limits := b.input.bounds
  obtain ⟨node,top⟩ := frame_bounds (j := j) (by omega) limits.2
  have high := b.input.high.1
  have ne : q ≠ addr j := by
    rintro rfl
    have := node.hi
    omega
  exact (b.exit_read out q ne (.inr hq)).trans (b.keep q (.inr (by omega)) (.inr hq))

#print axioms Offered.exit_above
end Alias29.U2752.HT3.Launch.Group
