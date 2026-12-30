import Top2752ScanTips

/-! Statement and proofs; built by the lead before landing.

A word below the packet floor is never written by a list insertion. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

theorem below_packet_writes {j c : Nat} {p : Word} (hj : j < 824) (low : p.toNat < 0x2000) :
    ¬ Writes j c p := by
  rintro (⟨h, -⟩ | h | ⟨h, -⟩)
  · omega
  · rw [h, addr_nat' hj] at low
    omega
  · have := lists_lo' hj
    omega

#print axioms below_packet_writes
end Alias29.U2752.Top.Mem
