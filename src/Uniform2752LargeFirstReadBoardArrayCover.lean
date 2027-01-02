import Uniform2752LargeFirstReadBoardArrays
import Uniform2752LargeFirstReadHeadLists

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
open Contacts.Sieve.Large Contacts.Sieve.Small
namespace Board
variable {q h : ℕ} {P : Plan q} {D : Finset (Bundle P)}
    {F N : Type} [DecidableEq F] [DecidableEq N] {t : Timeline} {c : Change}
local notation "X" => Board t c (Markers D) F N h

variable {y : Bundle P}

theorem array_large (w : Path) (j : ℕ) (loc : X → Interval)
    (marks : ∀ b, loc (mark b) = marked w j b)
    (hy : y ∈ D) (R : Finset Arc) (sub : R ⊆ y.1.toFinset) (ok : ∀ x ∈ R, Contacts.Sieve.Large.interior x) :
    ∃ src : Fin R.card → X, largeSites D y R ⊆ univ.image src ∧
      ∀ a x, excess loc (src x) a ≤ largeArray w j (loc a)
        (Contacts.Sieve.Large.age (Donor.headOrder R x).val) (Donor.headOrder R x).val.2 := by
  refine ⟨fun x => selectedLarge hy sub (Donor.headOrder R x),?_,?_⟩
  · rw [large_image hy sub]
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    obtain ⟨i,rfl⟩ := (Donor.headOrder R).surjective x
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  intro a x
  rw [largeArray_arc _ _ _ _ (ok _ (Donor.headOrder R x).property)]
  exact le_of_eq (edge_large w j loc marks hy _ a)

theorem array_small (w : Path) (j : ℕ) (loc : X → Interval)
    (marks : ∀ b, loc (mark b) = marked w j b)
    (hy : y ∈ D) (ok : ∀ i, inside (y.2 i)) :
    ∃ src : Fin (P.len y.1) → X, smallSites D y ⊆ univ.image src ∧
      ∀ a x, excess loc (src x) a ≤ smallArray w j (loc a) (y.2 x) := by
  refine ⟨atSmall hy,?_,?_⟩
  · rw [smallSites,dif_pos hy]
  intro a x
  rw [smallArray,if_pos (ok x),edge_small w j loc marks]

#print axioms array_large
#print axioms array_small
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
