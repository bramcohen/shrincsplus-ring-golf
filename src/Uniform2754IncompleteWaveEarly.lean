import Uniform2754IncompleteWavePrior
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
open Partial

def firstFour (a w : Path) (B : ℕ) :=
  ∃ s d x, B ≤ s ∧ s+d < B+4 ∧ markAt a w s d x ∧ (x < size d ∨ d = 0)

theorem earlySeparation {a w : Path} {B : ℕ} (old : claimed a w B (B+4))
    (new : firstFour a w (B+4)) : False := by
  obtain ⟨s,d,x,lo,hi,m,e⟩ := new
  rcases old with ⟨j,l,h,active⟩ | ⟨j,l,h,r,hr,y,v,u⟩
  · exact active (priorSilent m (by omega) (by omega) (by omega))
  rw [show s=j+1+(s-j-1) by omega] at m
  have gap := youngApart v hr u m e
  omega

theorem earlyDisjoint {k : Fin 3} {w : Path} {b : Bucket n} {B : ℕ}
    {C X : Finset (Fin n)} (live : activeSet k w b B C) (L : List ℕ)
    (lt : ∀ i ∈ L, i < 4) (ok : earlier (Event.tapes k b) w B L X)
    (Y : Finset (Fin n)) (next : ∀ a ∈ Y, firstFour (Event.path k (b a)) w (B+4)) :
    Disjoint (C ∪ X) Y := by
  have h := (priorOwners live L lt ok).2
  apply disjoint_left.mpr
  intro a ha hy
  apply earlySeparation _ (next a hy)
  apply h
  simp only [mem_union] at ha
  simp only [mem_sdiff,mem_compl]
  tauto

#print axioms earlyDisjoint
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
