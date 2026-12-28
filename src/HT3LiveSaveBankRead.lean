import HT3LaunchGroupFields2752
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

A state that preserves memory outside the frame area and outside a valid slot destination has the words of
the retained bank as in the earlier state. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

theorem save_bank_read {t u : MachineState} {d : Word} (slot : slotOK d)
    (keep : ∀ p : Word, (p.toNat < 0x2000 ∨ 0x2060 ≤ p.toNat) →
      (p.toNat < d.toNat ∨ d.toNat + 32 ≤ p.toNat) → t.getMem p = u.getMem p) :
    ∀ q, Retained.Bank q → t.getMem q = u.getMem q := by
  intro q bank
  have b := bank.1
  have e := slot.2.1
  exact keep q (.inr (by omega)) (.inr (by omega))

#print axioms save_bank_read
end Alias29.U2752.HT3.Launch.Group
