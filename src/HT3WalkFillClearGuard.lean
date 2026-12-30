import Top2752ScanVisit

/-! Statement and proofs; built by the lead before landing.

A root hit without twins fails the twin guard of the offer, so the offer returns at once. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

theorem fill_clear_guard {T : Leaves} {s t : MachineState} {y : Half}
    (h : FillOut (TopCombine.loc 0x5808 141) T 1 rootShapes.1 rootShapes.2 false s t (true, y))
    (tf : (y.l.twins || y.r.twins) = false) :
    ¬ ((t.setPC (0x5808 + 0x5c0)).getReg .x7 = 0 ∧
      (t.setPC (0x5808 + 0x5c0)).getReg .x26 ≠ 0) := by
  have x26 : t.getReg .x26 = 0 := by rw [h.twins, tf]; rfl
  rintro ⟨-, ne⟩
  rw [MachineState.getReg_setPC] at ne
  exact ne x26

#print axioms fill_clear_guard
end Alias29.U2752.Top.Mem
