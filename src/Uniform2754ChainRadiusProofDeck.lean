import Uniform2754ChainRadiusProofRoll
import Uniform2754ChainRadiusProofReduced
import Uniform2754SmallDueSeal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000

def deck (T : Ending) (last : Fin 3 → ℕ → Fin 4 → Marked → ℚ) : LossDeck :=
  fun i n d b s => if b.val=7 then last i n d s else
    Duty.TaggedTransfer.early (Event.width i) n b.val (T i n d) (Duty.start s)

def AtSeven (choose : Guide) (T : Ending) (last : Fin 3 → ℕ → Fin 4 → Marked → ℚ) :=
  ∀ i n, 3 ≤ n → n ≤ 28 → ∀ d,
    Duty.TaggedTransfer.finish (Event.width i) 26 d (netComputed choose i n d) (T i n d) ∧
    ∀ g : Fin n → Status, Well 7 g →
      firstLoss (Event.width i) 26 d (netComputed choose i n d) 3 7 g ≤ last i n d (detail 7 g)

theorem viaSeven {choose : Guide} {T : Ending} {last : Fin 3 → ℕ → Fin 4 → Marked → ℚ}
    (terminal : AtSeven choose T last) : Due choose (deck T last) := by
  intro i n lo hi d b hb g hg
  have hu : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
  obtain ⟨a,z⟩ := terminal i n lo hi d
  by_cases eq : b.val=7
  · have h : b=7 := Fin.ext eq
    subst b
    exact z g hg
  rw [dueAt,deck,if_neg eq,if_neg eq]
  exact Duty.TaggedTransfer.earlyBound hu a b (by omega) g _ (Duty.Tagged.start ⟨Duty.fits hg,hg.ready,hg.marks⟩)

def continuation (D : Menus) : Ending :=
  fun i n d incoming _ w => Duty.refinedTable (Event.width i) n (D i n d) incoming false w

def onLast (D : Menus) (i : Fin 3) (n : ℕ) (d : Fin 4) (s : Marked) :=
  Duty.refinedTable (Event.width i) n (D i n d) false true (Duty.start s)

def MenuChecks (choose : Guide) (D : Menus) :=
  ∀ i n, 3 ≤ n → n ≤ 28 → ∀ d,
    (∀ incoming g w, Duty.Tagged 7 g w →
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
    exact Duty.viaRefined hu fit (carry incoming g w fit)
  intro g well
  rw [Duty.newExit]
  exact Duty.viaRefined hu (Duty.Tagged.start ⟨Duty.fits well,well.ready,well.marks⟩) (entry g well)

#print axioms dutyMenus
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
