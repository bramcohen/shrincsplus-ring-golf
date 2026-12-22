import Uniform2754LightResumeMenu
import Uniform2754LightCachedInvoice

/-! UNTESTED. Choose how many tag tables to store separately for each
width. The same checkpoint suffices for every bill at that width. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

namespace FittedLoad

def checkpointInputs (F : FittedLoad) (t : Fin 28) (tags : Tags) (stop : Fin 3 → ℕ) :=
  TicketInputs.ofGrid t F.cuts F.first fun i m =>
    let saved := FitMenu.cached (F.base i) (tags i)
    if m ≤ stop i then saved m else
      FitMenu.resumeMenu (Event.width i) (t.val+1) (F.base i) (stop i)
        (saved (stop i)) (m-stop i)

theorem checkpointInputs_eq (F : FittedLoad) (t : Fin 28) (tags : Tags) (stop : Fin 3 → ℕ)
    (ok : ∀ i, FitMenu.CacheThrough (Event.width i) (t.val+1)
      (F.base i) F.last (tags i) (stop i)) :
    F.checkpointInputs t tags stop = F.inputs t := by
  unfold checkpointInputs inputs
  apply congrArg (TicketInputs.ofGrid t F.cuts F.first)
  funext i m
  by_cases h : m ≤ stop i
  · simp only [if_pos h]
    exact (ok i).exact m h
  · simp only [if_neg h, (ok i).resume_eq, Nat.add_sub_of_le (show stop i ≤ m by omega)]

#print axioms checkpointInputs_eq
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
