import Uniform2754IncompleteWaveAge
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

def claimed (a w : Path) (B r : ℕ) :=
  (∃ s, B ≤ s ∧ s < B+4 ∧ Reentry.event a w s ≠ .silent) ∨
    ∃ s, B ≤ s ∧ s < r ∧ ∃ j ≤ 8, ∃ x, markAt a w s j x ∧ (x < size j ∨ j = 0)

variable {k : Fin 3} {b : Bucket n} {r B : ℕ} {inner : Bool} {a : Fin n} {w : Path}

theorem conflictAge (lo : B ≤ r) (hi : r < B+4)
    (prior : claimed (Event.path k (b a)) w B r)
    (silent : inner = true → (Reentry.event (Event.path k (b a)) w (r+1)).arrival = false)
    (j : ℕ) (x : ℤ) (hit : present (Partial.frame w r) (Event.tapes k b) (r+1) inner
      (depthAt inner (r+1)) j x a) : 10 ≤ r+1-B+j := by
  by_contra bad
  have time := depthTime inner (r+1)
  have edge := presentEdge time hit
  have m : markAt (Event.path k (b a)) w r j x := hit.2.1
  rcases prior with ⟨s,l,u,v⟩ | ⟨s,_,u,d,dl,y,mark,bound⟩
  · have next : x = size j → (Reentry.event (Event.path k (b a)) w (r+1)).arrival = false := by
      intro eq
      subst x
      exact silent (rightmost time hit.1 hit.2.2).1
    exact v (youngQuiet m (by omega) edge next (by omega) (by omega))
  rw [show r = s+1+(r-s-1) by omega] at m
  have age := youngApart mark dl bound m edge
  omega

theorem conflictLimit (lo : B ≤ r) (hi : r < B+4)
    (prior : claimed (Event.path k (b a)) w B r)
    (silent : inner = true → (Reentry.event (Event.path k (b a)) w (r+1)).arrival = false) :
    let h := depthAt inner (r+1)
    widthAt h (levelOf (Partial.frame w r) (Event.tapes k b) (r+1) inner h a) ≤
      stretch h * 2^(r+1-B) :=
  ageWidth (by omega) (depthTime inner (r+1)) (conflictAge lo hi prior silent)

#print axioms conflictLimit
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
