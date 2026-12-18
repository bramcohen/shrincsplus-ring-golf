import Uniform2754ChainRimLedger
import Uniform2754SmallDueRoll
import Uniform2754SmallDueStart
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000

abbrev Ending := Fin 3 → ℕ → Fin 4 → Scalar

def deck (T : Ending) (last : Fin 3 → ℕ → Fin 4 → Marked → ℚ) : LossDeck :=
  fun i n d b s => if b.val=7 then last i n d s else
    Duty.early (Event.width i) n b.val (T i n d) (Duty.start s)

def AtSeven (choose : Guide) (T : Ending) (last : Fin 3 → ℕ → Fin 4 → Marked → ℚ) :=
  ∀ i n, 3 ≤ n → n ≤ 28 → ∀ d,
    Duty.finish (Event.width i) 26 d (netComputed choose i n d) (T i n d) ∧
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
  exact Duty.earlyBound hu a b (by omega) g _ ⟨Duty.fits hg,hg.ready,hg.marks⟩

#print axioms viaSeven
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
