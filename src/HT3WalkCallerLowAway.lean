import HT3WalkCallerBelowPacket
import Top2752ScanUseTurn
import Top2752ScanTipEnd

/-! Statement and proofs; built by the lead before landing.

Every word below the packet is away from a join combine. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

theorem caller_low_away {P : Nat} {p : Word} (hP : P < 412) (low : p.toNat < 0x2000) :
    Away P p := by
  have P8 : P < 824 := by omega
  obtain ⟨-, -, fl, -, o⟩ := out_facts P P8
  refine ⟨below_packet_writes P8 low, Or.inl ?_, Or.inl ?_⟩
  · omega
  · omega

#print axioms caller_low_away
end Alias29.U2752.Top.Mem
