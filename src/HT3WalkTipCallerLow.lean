import HT3WalkCallerBelowPacket
import Top2752ScanTipBatch
import Top2752ScanTipEnd
import Top2752ScanUseTurn

/-! Statement and proofs; built by the lead before landing.

A finished tip batch leaves every word below the packet unchanged. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

theorem tip_caller_low {s t : MachineState} {T : Leaves} {j : Nat} {H H' : Heap}
    (hj : j < 824) (h : TipDone s T 0x5808 j H t H') {p : Word} (low : p.toNat < 0x2000) :
    t.getMem p = s.getMem p := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, mem⟩ := h
  obtain ⟨-, -, fl, -, o⟩ := out_facts j hj
  refine mem p (below_packet_writes hj low) (Or.inl ?_) (Or.inl ?_)
  · have := addr_nat' hj; omega
  · omega

#print axioms tip_caller_low
end Alias29.U2752.Top.Mem
