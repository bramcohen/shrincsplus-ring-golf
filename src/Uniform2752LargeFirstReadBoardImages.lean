import Uniform2752LargeFirstReadBoardSlots

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
open Contacts.Sieve.Large Contacts.Sieve.Small
namespace Board
variable {q h : ℕ} {P : Plan q} {D : Finset (Bundle P)}
    {F N : Type} [DecidableEq F] [DecidableEq N] {t : Timeline} {c : Change}
local notation "X" => Board t c (Markers D) F N h

variable {y : Bundle P}

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

def atLarge (hy : y ∈ D) (x : ↥y.1.toFinset) : X :=
  mark (includeMark hy (.inl (largeIndex y.1 x)))

def atSmall (hy : y ∈ D) (i : Fin (P.len y.1)) : X :=
  mark (includeMark hy (.inr (smallIndex y i)))

theorem atLarge_inj (hy : y ∈ D) :
    Function.Injective (atLarge (t := t) (c := c) (F := F) (N := N) (h := h) hy) := by
  intro x z eq
  exact largeIndex_inj _ (Sum.inl.inj
    ((includeMark hy).injective (Sum.inl.inj (Sum.inl.inj eq))))

def largeSites (D : Finset (Bundle P)) (y : Bundle P) (R : Finset Arc) : Finset (Board t c (Markers D) F N h) :=
  if hy : y ∈ D then
    (univ.filter fun x : ↥y.1.toFinset => x.val ∈ R).image (atLarge hy) else ∅

def smallSites (D : Finset (Bundle P)) (y : Bundle P) : Finset (Board t c (Markers D) F N h) :=
  if hy : y ∈ D then univ.image (atSmall hy) else ∅

theorem marker_cover (hy : y ∈ D) (nd : y.1.Nodup)
    (A B : Finset Arc) (sub : y.1.toFinset ⊆ A ∪ B) :
    (firstSites D y : Finset X) ⊆
      (largeSites D y A ∪ smallSites D y) ∪ largeSites D y B := by
  simp only [firstSites,largeSites,smallSites,dif_pos hy]
  refine image_subset_iff.mpr fun z _ => ?_
  cases z with
  | inl i =>
    let x : ↥y.1.toFinset := ⟨y.1.get i,List.mem_toFinset.mpr (List.get_mem _ i)⟩
    have eq : atLarge hy x = (mark (includeMark hy (.inl i)) : X) := by
      unfold atLarge x
      rw [largeIndex_get _ nd]
    rcases mem_union.mp (sub x.property) with ha|hb
    · exact mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,ha⟩,eq⟩))
    exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hb⟩,eq⟩)
  | inr i =>
    obtain ⟨a,rfl⟩ := small_onto y i
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨a,mem_univ _,rfl⟩))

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

end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
