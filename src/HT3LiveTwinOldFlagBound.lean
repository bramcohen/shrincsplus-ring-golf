import HT3LiveTwinSlotEnd

/-! Statement and proofs; built by the lead before landing.

The old flag word of every scanned slot of a layout lies below the end of the entries. -/
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s : MachineState} {n : Nat}

theorem Layout.old_flag_lt (h : Layout s n) {i : Nat} (hi : i < n) :
    (TopTwins.slot s i + 24).toNat < (s.getReg .x8).toNat := by
  have e := h.slot_end_le hi
  have r := h.room
  have small : MEMORY_BYTES < 2^64 := by decide
  have w : (24 : Word).toNat = 24 := rfl
  rw [BitVec.toNat_add_of_lt (by omega), w]
  omega

#print axioms Layout.old_flag_lt
end Alias29.U2752.TopTwins
