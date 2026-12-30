import Uniform2752LargeFirstReadBoardTripleCost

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

theorem triple_sites (hy : y ∈ D) (nd : y.1.Nodup) (nil : P.len y.1 = 0) :
    (firstSites D y : Finset X) = univ.image (atLarge hy) := by
  ext a
  constructor
  · intro ha
    obtain ⟨i,rfl⟩ := mem_firstSites hy ha
    cases i with
    | inl i =>
      refine mem_image.mpr ⟨⟨y.1.get i,List.mem_toFinset.mpr (List.get_mem _ i)⟩,mem_univ _,?_⟩
      unfold atLarge
      rw [largeIndex_get _ nd]
    | inr i =>
      obtain ⟨x,_⟩ := small_onto y i
      have := x.isLt
      omega
  intro ha
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  rw [firstSites,dif_pos hy]
  exact mem_image.mpr ⟨.inl (largeIndex y.1 x),mem_univ _,rfl⟩

#print axioms triple_sites
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
