import Uniform2754SmallDueTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000

abbrev Menus := Fin 3 → ℕ → Fin 4 → Duty.Menu

def continuation (D : Menus) : Ending :=
  fun i n d incoming _ w => Duty.table (Event.width i) n (D i n d) incoming false w

def onLast (D : Menus) (i : Fin 3) (n : ℕ) (d : Fin 4) (s : Marked) :=
  Duty.table (Event.width i) n (D i n d) false true (Duty.start s)

def MenuChecks (choose : Guide) (D : Menus) :=
  ∀ i n, 3 ≤ n → n ≤ 28 → ∀ d,
    (∀ incoming g w, Duty.LegalFits 7 g w →
      Duty.Supports (Event.width i) 26 d (netComputed choose i n d) incoming false g w (D i n d)) ∧
    (∀ g : Fin n → Status, Well 7 g →
      Duty.Supports (Event.width i) 26 d (netComputed choose i n d) false true g
        (Duty.start (detail 7 g)) (D i n d))

theorem dutyMenus {choose : Guide} {D : Menus} (checks : MenuChecks choose D) :
    Due choose (deck (continuation D) (onLast D)) := by
  apply viaSeven
  intro i n lo hi d
  have hu : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
  obtain ⟨carry,entry⟩ := checks i n lo hi d
  constructor
  · intro incoming seen g w fit
    rw [Duty.priorExit]
    exact Duty.viaTable hu fit.toFullFits (carry incoming g w fit)
  intro g well
  rw [Duty.newExit]
  exact Duty.viaTable hu (Duty.fits well) (entry g well)

#print axioms dutyMenus
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
