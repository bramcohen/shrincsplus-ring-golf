import Uniform2754IncompleteWaveConflict
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteSlots.Policy (Stock)

theorem innerApart {a : Fin n} {j : ℕ} {x : ℤ}
    (out : f.marker p t 0 0 a)
    (hit : present f p t true 10 j x a) : False := by
  obtain ⟨l,m,z,v,c⟩ := hit
  obtain ⟨rfl,rfl⟩ := FrameOf.oneMark out m (by decide) (by omega)
  norm_num [segment,leftEdge,stretch,spanUnits,FrameOf.covers,size] at v c
  omega

theorem Ready.restrict {s : Stock} {fit : Fits n} {A : Finset (Fin n)}
    {k : Finset (Fin n) → ℚ≥0} {i d : ℕ} {inner : Bool}
    (ready : Ready fit i inner s d A k) (D : Finset (Fin n))
    (keep : ∀ j w (X : Finset (Fin n)), fit (.band i inner j w X.card) X → Disjoint X D) :
    Ready fit i inner s d (A \ D) k := by
  induction s generalizing A k d with
  | nil => exact ready
  | cons z s ih =>
    obtain ⟨w,a⟩ := z
    obtain ⟨V,sub,size,rest⟩ := ready
    have dis := keep _ _ V (rest V (Subset.refl _)).1
    refine ⟨V,?_,size,?_⟩
    · exact fun _ m => mem_sdiff.mpr ⟨sub m,disjoint_left.mp dis m⟩
    intro X hx
    obtain ⟨test,next⟩ := rest X hx
    refine ⟨test,?_⟩
    have eq : (A \ D) \ X = (A \ X) \ D := by ext; simp; tauto
    rw [eq]
    exact ih next

theorem Stocked.restrict {c : Capacity} {inner : Bool} {i t q p : ℕ}
    {fit : Fits n} {A : Finset (Fin n)} {k : Finset (Fin n) → ℚ≥0}
    (ok : Stocked c inner i t q p fit A k) (D : Finset (Fin n))
    (keep : ∀ j w (X : Finset (Fin n)), fit (.band i inner j w X.card) X → Disjoint X D) :
    Stocked c inner i t q p fit (A \ D) k := by
  obtain ⟨s,eq,small,enough,h⟩ := ok
  exact ⟨s,eq,small,enough,h.restrict D keep⟩

#print axioms innerApart
#print axioms Stocked.restrict
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
