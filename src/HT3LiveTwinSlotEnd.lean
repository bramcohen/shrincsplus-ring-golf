import TopTwins

/-! Statement and proofs; built by the lead before landing.

Every scanned slot of a layout ends, thirty-two bytes later, at or before the end of the entries. -/
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s : MachineState} {n : Nat}

theorem Layout.slot_end_le (h : Layout s n) {i : Nat} (hi : i < n) :
    (TopTwins.slot s i).toNat + 32 ≤ (s.getReg .x8).toNat := by
  have e := h.slot_bound hi
  have r := h.entries
  omega

#print axioms Layout.slot_end_le
end Alias29.U2752.TopTwins
