import HT3LiveTwinExitKeep
import HT3LiveTwinFreshFlagApart
import HT3LiveTwinSlotEnd

/-! Statement and proofs; built by the lead before landing.

After the exit of a twin scan, memory is as it was at every address below the frame. -/
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Exit.keep_below_frame {s t : MachineState} {n : Nat} {base : Word}
    (h : Layout s n) (out : Exit s t n base) (q : Word)
    (low : q.toNat < (s.getReg .x4).toNat) : t.getMem q = s.getMem q := by
  have before := h.before
  apply out.keep_other q
  · intro eq
    have e := congrArg BitVec.toNat eq
    omega
  · exact h.fresh_flag_apart q (.inl (by omega))
  · intro i hi
    have bound := h.slot_bound hi
    have last := h.slot_end_le hi
    exact flag_apart (s.getReg .x16) (s.getReg .x8) (TopTwins.slot s i) q h.room
      (by omega) (by omega) (.inl (by omega))

#print axioms Exit.keep_below_frame
end Alias29.U2752.TopTwins
