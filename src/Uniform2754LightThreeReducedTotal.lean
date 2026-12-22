import Uniform2754LightThreeRestart
import Uniform2754LightThreeExactRatio

/-! UNTESTED. The total used by the mirror route skips all three free
entries and never evaluates a fitted terminal tag. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def reducedThree (base : Fin 3 → ℕ → Menu) :=
  let F := three base
  TicketInputs.ofGrid 2 F.cuts F.first (fun i => FitMenu.threeMenus (Event.width i) (F.base i))

def threeUnits (base : Fin 3 → ℕ → Menu) (b : ℕ) (i : Fin 3) :=
  if b = 7 then 0 else if b = 6 then
    leastUnit (threeRatioSix base i) (billWeight 2 i.val) (stagePair 6)
  else ((reducedThree base).bill 2 b i.val).2

theorem threeTotal_eq (base : Fin 3 → ℕ → Menu)
    (neutral : ∀ i, ∀ g, ∀ j < 4, base i 0 g j = S) :
    ((three base).inputs 2).total 2 =
      ((List.range 24).map fun j =>
        threeUnits base (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum := by
  have same : reducedThree base = (three base).inputs 2 := by
    unfold reducedThree inputs
    apply congrArg (TicketInputs.ofGrid 2 (three base).cuts (three base).first)
    funext i
    apply FitMenu.threeMenus_eq
    intro g j hj
    change max 1 (base i 0 g j) = S
    rw [neutral i g j hj, max_eq_right (by decide : 1 ≤ S)]
  have row (b : ℕ) (i : Fin 3) :
      (((three base).inputs 2).bill 2 b i.val).2 = threeUnits base b i := by
    unfold threeUnits
    split
    · subst b
      exact TicketInputs.bill_seven_zero ((three base).inputs 2) 2 i rfl
    split
    · subst b
      simp only [TicketInputs.bill, autoBill, threeRatioSix_eq base i (neutral i)]
    · rw [same]
  unfold TicketInputs.total
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact row (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩

#print axioms threeTotal_eq
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
