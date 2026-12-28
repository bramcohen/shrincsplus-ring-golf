import HT3LiveTwinFlagApart
import HT3LiveTwinSlotEnd

/-! Statement and proofs; built by the lead before landing.

A word outside the interval of a full scan is not the label word of any scanned record. -/
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Layout.old_flag_apart {s : MachineState} {n : Nat} (h : Layout s n) {i : Nat} (hi : i < n)
    (q : Word) (out : q.toNat < (s.getReg .x16).toNat ∨ (s.getReg .x8).toNat + 32 ≤ q.toNat) :
    q ≠ TopTwins.slot s i + 24 := by
  have lo := h.slot_bound hi
  have up := h.slot_end_le hi
  exact flag_apart (s.getReg .x16) (s.getReg .x8) (TopTwins.slot s i) q h.room (by omega) (by omega) out

#print axioms Layout.old_flag_apart
end Alias29.U2752.TopTwins
