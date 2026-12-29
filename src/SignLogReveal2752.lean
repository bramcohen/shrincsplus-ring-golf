import SignLogRevealWindow2752
import SignPathHandoff

/-! See docs/reduction/SignLogReveal2752.md. -/
namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.U2752.Signer.Scan
open Attached (Inputs Layer lower Handoff revealSteps revealCycles advanceCost)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

def revealWindows : Direct.Windows :=
  [(0x1d68,42),(0x1f0c,26),(0x2054,23),(0x3748,4),(0x3e08,33),
   (0x41ec,4),(0x491c,34),(0x69cc,99),(0x6b6c,39)]

theorem reveal_valid : revealWindows.all (Direct.valid (Direct.checked revealWindows)) := by decide +kernel

variable {s t : MachineState} {l : Layer} {r k : ℕ} {p : Lower.Pairs}

theorem reveal_advance (a : Inputs l r k p s) (path : Lower.Output (lower l) r k p s t) :
    ∃ u v, Steps image t (revealSteps l) (revealCycles l) u ∧
      u.pc = Attached.afterReveal l ∧ u.getReg .x2 = 0x18d0 ∧
      Reveal.Frame t u (Attached.markBase l) (Attached.markBase l + 24*Attached.count l) ∧
      Attached.revealed l s u ∧ Steps image u (advanceCost l) (advanceCost l) v ∧
      Handoff l r k p s v ∧ ∀ x, x ≠ 0x18f8 → v.getMem x = u.getMem x := by
  obtain ⟨u,copy,here,x2,frame,marks⟩ := a.reveal path
  obtain ⟨v,call,jump,base,pad⟩ := Attached.advance here x2
  have first : Direct.inside revealWindows t.pc := by rw [path.pc]; cases l <;> decide
  have second : Direct.inside revealWindows u.pc := by rw [here]; cases l <;> decide
  exact ⟨u,v,Direct.transport reveal_valid first copy,here,x2,frame,marks,
    Direct.transport reveal_valid second call,Attached.assemble a path frame marks jump base pad,pad⟩

end Alias29.U2752.SignerLog.Scan
