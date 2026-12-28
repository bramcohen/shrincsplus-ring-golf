import HT3LaunchOffer2752
import HT3LiveTwinExitKeep
import HT3LiveTwinFreshFlagApart
import HT3LiveTwinSlotEnd

/-! Statement and proofs; built by the lead before landing.

After the twin scan of an offered tip, memory is as it was at every address outside the frame, below the
cursor or at least thirty-two bytes above the record. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode)
set_option autoImplicit false

theorem Offered.exit_read {m : Mode} {h : Hash} {u v y : MachineState} {j n : Nat} {a d base : Word}
    (b : Offered m h u v j a d n) (out : TopTwins.Exit v y n base) (q : Word)
    (ne : q ≠ addr j) (away : q.toNat < a.toNat ∨ d.toNat + 32 ≤ q.toNat) :
    y.getMem q = v.getMem q := by
  have l := b.layout
  have outside : q.toNat < (v.getReg .x16).toNat ∨ (v.getReg .x8).toNat + 32 ≤ q.toNat := by
    rw [b.cursor, b.slot]
    exact away
  apply out.keep_other q
  · rw [b.frame]
    exact ne
  · exact l.fresh_flag_apart q outside
  · intro i hi
    have bound := l.slot_bound hi
    have last := l.slot_end_le hi
    exact TopTwins.flag_apart (v.getReg .x16) (v.getReg .x8) (TopTwins.slot v i) q l.room
      (by omega) (by omega) outside

#print axioms Offered.exit_read
end Alias29.U2752.HT3.Launch.Group
