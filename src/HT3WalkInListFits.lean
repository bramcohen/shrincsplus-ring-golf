import SignLogHT3WalkRecords2752
import TopReturn2752

/-! Statement and proofs; built by the lead before landing.

A record of a frame's current list is a valid pair of aligned 64-bit loads. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem InList.fits {s : MachineState} {j : Nat} {p : Word} (lists : Lists s) (lo : 2 ≤ j)
    (hi : j < 824) (h : InList s j p) : Alias29.U2752.TopCall.Fits p := by
  obtain ⟨i, eq, room⟩ := h
  obtain ⟨a, b, c⟩ := lists j lo hi
  exact Alias29.U2752.TopCall.fits_of_bounds (by omega) (by omega)

#print axioms InList.fits
end Alias29.U2752.SignerLog.HT3Walk
