import SignLogCapLowerChoose2752
import TopSeekRows

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Seek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

open TopSeek
variable {im : Image} {base : Word} {s : MachineState}

theorem Window.resume (c : Window im base) (pc : s.pc = loc base 18)
    (child : Span (s.getReg .x4) 64) (par : Span (field s 20) 64)
    (sibling : Span (s.getReg .x4 ^^^ 64) 64) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = loc base 24 ∧ Kept s t ∧
      t.getReg .x4 = field s 20 ∧ t.getReg .x9 = s.getReg .x4 ∧
      t.getReg .x8 = s.getReg .x4 ^^^ 64 ∧
      t.getReg .x13 = word s (field s 20) 24 ∧
      t.getReg .x14 = side (word s (field s 20) 24) ∧
      t.getReg .x16 = first s (s.getReg .x4 ^^^ 64) := by
  have run := c.segment parent rfl (by decide) (by intro l; cases l <;> rfl) pc (by
    simp only [Result.obligs, parent.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨sibling.1, sibling.load 0 (by decide) (by decide),
      par.1, par.load 24 (by decide) (by decide), child.1, child.load 20 (by decide) (by decide)⟩)
  exact ⟨_, run, dest (x := 0x1018) rfl (by decide), kept rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms Window.resume
end Alias29.U2752.LogHeap.Seek
