import HT3LiveTwinFlagApart

/-! Statement and proofs; built by the lead before landing.

A word outside the interval from the cursor through the fresh record is not the label word of the fresh
record. -/
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Layout.fresh_flag_apart {s : MachineState} {n : Nat} (h : Layout s n) (q : Word)
    (out : q.toNat < (s.getReg .x16).toNat ∨ (s.getReg .x8).toNat + 32 ≤ q.toNat) :
    q ≠ s.getReg .x8 + 24 := by
  have e := h.entries
  exact flag_apart (s.getReg .x16) (s.getReg .x8) (s.getReg .x8) q h.room (by omega) le_rfl out

#print axioms Layout.fresh_flag_apart
end Alias29.U2752.TopTwins
