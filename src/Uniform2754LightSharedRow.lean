import Uniform2754LightSharedTags
import Uniform2754LightTicketProjection
import Uniform2754LightFittedLoad

/-! UNTESTED. Row one uses the same predecessor and core table as
the root, plus the fields with nonzero inherited second tag. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def sharedInputs (F : FittedLoad) (t : Fin 28) (slots extra : Fin 3 → ℕ → ℕ) : TicketInputs :=
  { F.inputs t with menus := fun i _ => FitMenu.sharedMenu (F.base i 5) (slots i) (extra i) }

theorem shared_bill_one (F : FittedLoad) (t : Fin 28) (i : Fin 3)
    (slots extra : Fin 3 → ℕ → ℕ) (prev : Menu)
    (saved : prev = FitMenu.chain (Event.width i) (t.val+1) (F.base i) F.last 4)
    (core : FitMenu.checkTwoTags (FitMenu.liveStep (Event.width i) 2 (t.val+1)
      (F.base i 5) prev) (slots i) = true)
    (more : FitMenu.checkExtra (FitMenu.liveStep (Event.width i) 2 (t.val+1)
      (F.base i 5) prev) (extra i) = true) :
    (F.inputs t).bill t 1 i.val = (F.sharedInputs t slots extra).bill t 1 i.val := by
  have eq : FitMenu.advanceMenu (Event.width i) 2 (t.val+1) (F.base i 5) prev =
      FitMenu.chain (Event.width i) (t.val+1) (F.base i) F.last 5 := by
    rw [saved]
    exact FitMenu.advanceMenu_eq _ _ 4 _ _
  rw [FitMenu.liveStep, FitMenu.liveFit_eq] at more
  have row := FitMenu.sharedMenu_row
    (FitMenu.sameTwoTags_of_check _ _ _ _ _ core) (extra := extra i) more
  rw [eq] at row
  exact TicketInputs.interior_eq (F.inputs t) t 1 (by decide) (by decide) i
    (fun j _ => FitMenu.sharedMenu (F.base j 5) (slots j) (extra j)) row

#print axioms shared_bill_one
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
