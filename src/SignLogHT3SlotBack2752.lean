import SignLogHT3SlotSigner2752
import SignLogCapTopBack2752

/-! See docs/reduction/SignLogHT3SlotBack2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Return
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open HT3
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem Returned.topBack {entry s t : MachineState} (out : Returned s t)
    (log : s.getMem SignerLog.Log.LOG = 0)
    (seed : ∀ q : Word, q = 16 ∨ q = 24 → s.getMem q = entry.getMem q)
    (ready : ∀ u m n i j, Root.Accepted u t 0x1010 m n i j →
      Root.Readable u i j ∧ Root.Workspace entry u) :
    ∃ mark : Mark, LogCap.TopBack entry t mark t := by
  by_cases zero : t.getReg .x10 = 0
  · exact ⟨Root.mark t 0 0, LogCap.top_zero out.1 zero⟩
  obtain ⟨u,m,n,i,j,acc⟩ := out.2.1 zero
  obtain ⟨read,work⟩ := ready u m n i j acc
  refine ⟨Root.mark u i j,out.1,fun _ => ⟨rfl,acc.chosen read work,
    (out.2.2 _ (by decide : SignerLog.Log.LOG ∈ ([16,24,0x58200] : List Word))).trans log,?_⟩⟩
  intro q h
  exact (out.2.2 q (by rcases h with rfl|rfl <;> decide)).trans (seed q h)

#print axioms Returned.topBack
end Alias29.U2752.SignerLog.HT3Return
