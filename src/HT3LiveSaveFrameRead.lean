import HT3LaunchGroupFields2752

/-! Statement and proofs; built by the lead before landing.

A state that preserves memory outside the frame area and outside a valid slot destination has the
frame word at the address of the frame of index 1 to below 824 as in the earlier state. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

theorem save_frame_read {t u : MachineState} {j : Nat} {d : Word} (lo : 1 ≤ j) (hj : j < 824)
    (slot : slotOK d)
    (keep : ∀ p : Word, (p.toNat < 0x2000 ∨ 0x2060 ≤ p.toNat) →
      (p.toNat < d.toNat ∨ d.toNat + 32 ≤ p.toNat) → t.getMem p = u.getMem p) :
    t.getMem (addr j) = u.getMem (addr j) := by
  obtain ⟨node,top⟩ := frame_bounds (j := j) lo hj
  have low := slot.1
  exact keep (addr j) (.inr node.lo) (.inl (by omega))

#print axioms save_frame_read
end Alias29.U2752.HT3.Launch.Group
