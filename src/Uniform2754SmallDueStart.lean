import Uniform2754SmallDueInput
import Uniform2754OrdinaryHistoryProbePickBandsDetail
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
open Contacts Finset History2754Arrival
open Ordinary2754.Triple.Seam.PhysicalSum.Bands
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H] {b a : ℕ} {g : H → Status}

def start (s : Cohorts.Marked) : Window :=
  ⟨s.base.lit,s.base.one,s.base.two,s.base.three,s.one,s.two,s.three⟩

theorem fits (h : Well b g) : FullFits b g (start (Cohorts.detail b g)) := by
  have k : atAge b g 0 = Cohorts.live g := by
    ext j
    simp only [atAge,Cohorts.live,mem_filter,mem_univ,true_and,(legalAge (legalInput h j)).1]
  have x := ageEq (a:=1) h (by decide) (by decide)
  have y := ageEq (a:=2) h (by decide) (by decide)
  have z := ageEq (a:=3) h (by decide) (by decide)
  refine ⟨restricted h,congrArg Finset.card k,congrArg Finset.card x,congrArg Finset.card y,
    (congrArg Finset.card z).le,covered (a:=1) h (by decide),covered (a:=2) h (by decide),
    covered (a:=3) h (by decide),validTag h 1,validTag h 2,validTag h 3,?_⟩
  change (Cohorts.live g).card + (Cohorts.layer b 1 g).card + (Cohorts.layer b 2 g).card +
    (Cohorts.layer b 3 g).card ≤ _
  rw [←k,←x,←y,←z]
  have r := card_le_univ (atAge b g 0 ∪ atAge b g 1 ∪ atAge b g 2 ∪ atAge b g 3)
  have sep (i j : ℕ) (ne : i ≠ j) : Disjoint (atAge b g i) (atAge b g j) :=
    separateAges (Subset.refl _) (Subset.refl _) ne
  rw [card_union_of_disjoint (disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr ⟨sep 0 3 (by decide),sep 1 3 (by decide)⟩,sep 2 3 (by decide)⟩),
    card_union_of_disjoint (disjoint_union_left.mpr ⟨sep 0 2 (by decide),sep 1 2 (by decide)⟩),
    card_union_of_disjoint (sep 0 1 (by decide))] at r
  exact r
#print axioms fits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
