import Uniform2752LargeFirstReadBoardSlices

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

def selectedLarge (hy : y ∈ D) {R : Finset Arc} (sub : R ⊆ y.1.toFinset) (x : ↥R) : X :=
  atLarge hy ⟨x.val,sub x.property⟩

theorem selected_inj (hy : y ∈ D) {R : Finset Arc} (sub : R ⊆ y.1.toFinset) :
    Function.Injective (selectedLarge (t := t) (c := c) (F := F) (N := N) (h := h) hy sub) := by
  intro x z eq
  have hsub := atLarge_inj hy eq
  exact Subtype.ext (congrArg (fun v : ↥y.1.toFinset => v.val) hsub)

theorem large_image (hy : y ∈ D) {R : Finset Arc} (sub : R ⊆ y.1.toFinset) :
    (largeSites D y R : Finset X) = univ.image (selectedLarge hy sub) := by
  rw [largeSites,dif_pos hy]
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨⟨x.val,(mem_filter.mp hx).2⟩,mem_univ _,rfl⟩
  intro hz
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨⟨x.val,sub x.property⟩,mem_filter.mpr ⟨mem_univ _,x.property⟩,rfl⟩

#print axioms large_image
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
