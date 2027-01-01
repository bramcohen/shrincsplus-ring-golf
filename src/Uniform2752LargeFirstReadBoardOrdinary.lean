import Uniform2752LargeFirstReadLift
import Uniform2752LargeFirstFootprint

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Uniform2752InteriorBandTariff
namespace Board

def pool (w : Path) (U : Finset ℕ) (j : ℕ) (T : ℕ → Terms) :=
  univ.biUnion fun s : ↥U => (Refresh.menu w j s.val (T s.val)).biUnion (pickSites w s.val)

theorem covered {w : Path} {U : Finset ℕ} {j : ℕ} {T : ℕ → Terms} {n : ↥U → Refresh.Pick}
    (mem : n ∈ plans w U j T) : footprint w U n ⊆ pool w U j T := by
  intro v hv
  obtain ⟨s,hs,hv⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨s,hs,mem_biUnion.mpr ⟨n s,Fintype.mem_piFinset.mp mem s,hv⟩⟩

variable {H N : Type} {t : Timeline} {c : Change} {h : ℕ}
    {A B : Finset (ℕ × ℕ)}

def includeSite (sub : A ⊆ B) : ↥A ↪ ↥B where
  toFun v := ⟨v.val,sub v.property⟩
  inj' := fun _ _ e => Subtype.ext (congrArg (fun x : ↥B => x.val) e)

variable [DecidableEq H] [DecidableEq N]

def ordinary (B A : Finset (ℕ × ℕ)) : Finset (Board t c H (↥B) N h) :=
  (univ.filter fun v : ↥B => v.val ∈ A).image paid

theorem ordinary_union (w : Path) (U : Finset ℕ) (n : ↥U → Refresh.Pick)
    (sub : footprint w U n ⊆ B) :
    (univ.image fun v => paid (includeSite sub v) : Finset (Board t c H (↥B) N h)) =
      univ.biUnion fun s : ↥U => ordinary B (pickSites w s.val (n s)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    obtain ⟨s,hs,mem⟩ := mem_biUnion.mp v.property
    exact mem_biUnion.mpr ⟨s,hs,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,mem⟩)⟩
  · intro hz
    obtain ⟨s,hs,mem⟩ := mem_biUnion.mp hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp mem
    exact mem_image.mpr ⟨⟨v.val,mem_biUnion.mpr ⟨s,hs,(mem_filter.mp hv).2⟩⟩,mem_univ _,rfl⟩

#print axioms ordinary_union
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
