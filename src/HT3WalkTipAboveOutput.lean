import Top2752ScanRetryTip
import Top2752ScanUseStep

/-! Statement and proofs; built by the lead before landing.

A finished tip leaves every word above its output list unchanged. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

variable {s t : MachineState} {j : Nat} {T : Leaves} {H H' : Heap} {b : Word}

theorem tip_above_output (done : TipDone s T b j H t H') (lo : 412 ≤ j) (hi : j < 824)
    {p : Word} (above : outAt j + 20 ≤ p.toNat) : t.getMem p = s.getMem p := by
  obtain ⟨_, -, -, -, -, -, -, -, -, -, -, mem⟩ := done
  have low := lists_lo' hi
  have facts := (out_facts j hi).2.2.1
  rw [cap_tip lo] at facts
  have far : ¬ Writes j 5 p := far_not_writes hi (by omega)
  exact mem p far (.inr (by omega)) (.inr above)

#print axioms tip_above_output
end Alias29.U2752.Top.Mem
