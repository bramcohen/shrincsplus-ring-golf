import SignLogCapLeafGuard2752
import SignLogOfferStart2752

/-! See docs/reduction/FreshSearchSetupGuard2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Environment)
open TargetStages.Issue (Prefix)
open PathWindow (portCode port_at ports_run setupCost setup_prefix_avoiding slice slice_at slice_run)
open Leaf (lowerPhaseGuard)
open LowerFrames (resumePC seekPC)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layer} {s : MachineState}

private theorem ports_clear (l : Layer) (u : MachineState)
    (lo : (resumePC l).toNat ≤ u.pc.toNat)
    (hi : u.pc.toNat < (resumePC l).toNat + 4 * (portCode l).length) :
    ¬ lowerPhaseGuard l u := by
  intro hit
  cases l <;> rcases hit with pc | pc <;> rw [pc] at lo hi <;>
    first | exact absurd lo (by decide) | exact absurd hi (by decide)

theorem begin_search_guarded (h : Hash) (pc : s.pc = resumePC l)
    (env : Environment l s) (zero : pad s = 0) :
    ∃ t n, FixedSegment image h (fun w => w = t) s 0 (40 + setupCost l) ∧
      Prefix image h (lowerPhaseGuard l) s t n ∧ n ≤ 40 + setupCost l ∧
      LogHeap.First l s t ∧ Environment l t ∧ pad t = 0 := by
  have sliced : CodeAt (slice (resumePC l) (portCode l)) (resumePC l) (portCode l) := by
    cases l <;> exact slice_at (by decide) (by decide) (by decide)
  obtain ⟨v, run, ports⟩ := ports_run sliced pc
  obtain ⟨lead, quiet⟩ := slice_run (port_at l) (ports_clear l) run
  have init : ∀ u : MachineState, (LowerFrames.start l).toNat ≤ u.pc.toNat →
      u.pc.toNat < (LowerFrames.start l).toNat + 4 * (LogHeap.words l).length →
      ¬ lowerPhaseGuard l u := by
    intro u lo hi hit
    rw [LogHeap.code_length] at hi
    cases l <;> rcases hit with pc | pc <;> rw [pc] at lo hi <;>
      first | exact absurd lo (by decide) | exact absurd hi (by decide)
  have seek : ∀ u : MachineState, (seekPC l).toNat ≤ u.pc.toNat →
      u.pc.toNat < (seekPC l).toNat + 4 * (LogHeap.Seek.words l).length →
      ¬ lowerPhaseGuard l u := by
    intro u lo hi hit
    have len : (LogHeap.Seek.words l).length = 65 := by cases l <;> rfl
    rw [len] at hi
    cases l <;> rcases hit with pc | pc <;> rw [pc] at lo hi <;>
      first | exact absurd lo (by decide) | exact absurd hi (by decide)
  have clear : ∀ u : MachineState, 0x3be8 ≤ u.pc.toNat →
      u.pc.toNat < 0x3c18 → ¬ lowerPhaseGuard l u := by
    intro u lo hi hit
    cases l <;> rcases hit with pc | pc <;> rw [pc] at lo hi <;>
      first | exact absurd lo (by decide) | exact absurd hi (by decide)
  obtain ⟨t,j,c,rest,le,lim,path,_,first⟩ := setup_prefix_avoiding h ports init seek clear
  have saved := first.mem 0xb2000 (by decide) (by decide) (.inr (by cases l <;> decide))
  have frame := installed first
  refine ⟨t,10+j,?_,(quiet.sound h).1.trans path,by omega,first,
    ⟨first.state.trans env.state,saved.trans env.link,frame.counts env.tab⟩,
    (installed_pad first).trans zero⟩
  exact (FixedSegment.steps (lead.trans rest)
    (FixedSegment.next (post := fun w => w = t) rfl)).weaken le_rfl (by omega)

#print axioms begin_search_guarded
end Alias29.U2752.SignerLog.Scan.Offers
