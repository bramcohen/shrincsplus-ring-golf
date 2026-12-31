import Top2752ScanTipBatch
import Top2752ScanTipEnd

/-! Statement and proofs; built by the lead before landing.

A finished tip batch leaves every word between the packet and the lists unchanged. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

theorem tip_caller_middle {s t : MachineState} {T : Leaves} {j : Nat} {H H' : Heap}
    (hj : j < 824) (h : TipDone s T 0x5808 j H t H') {p : Word} (lo : 0x2060 ≤ p.toNat)
    (hi : p.toNat < 0x80000) : t.getMem p = s.getMem p := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, mem⟩ := h
  obtain ⟨-, -, fl, -, o⟩ := out_facts j hj
  exact mem p (writes_low hj lo (by omega)) (Or.inl (by omega)) (Or.inl (by omega))

#print axioms tip_caller_middle
end Alias29.U2752.Top.Mem
