import Top2752ScanUseTurn
import Top2752ScanTipEnd

/-! Statement and proofs; built by the lead before landing.

Every word between the packet and the lists is away from a join combine. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

theorem join_caller_middle_away {j : Nat} {p : Word} (hj : j < 412) (lo : 0x2060 ≤ p.toNat)
    (hi : p.toNat < 0x80000) : Away j p := by
  have j8 : j < 824 := by omega
  obtain ⟨-, -, -, -, o⟩ := out_facts j j8
  have ow := (out_facts j j8).2.2.1
  refine ⟨writes_low j8 lo (by omega), Or.inl ?_, Or.inl ?_⟩
  · omega
  · omega

#print axioms join_caller_middle_away
end Alias29.U2752.Top.Mem
