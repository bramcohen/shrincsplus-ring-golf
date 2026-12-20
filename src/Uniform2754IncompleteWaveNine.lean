import Uniform2754IncompleteWaveLanding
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
open Terminal
variable {k : Fin 3} {C T : ℕ} {r x : Ticket} {v : Role}

def Near (a w : Path) (t : ℕ) :=
  ∃ z : ℤ, Geometry.same z ((a.site t).val - (w.site t).val : ℤ) ∧ -2 ≤ z ∧ z ≤ 2

theorem nine (le : T ≤ C) (near : Near (Event.path k x) (Event.path k r) T)
    (land : Landing k C r x v) : T+9 ≤ C+v.lag := by
  obtain ⟨z,u,l,h⟩ := near
  obtain ⟨tr,_,y,lo,hi,eq⟩ := land
  let g := C+v.lag-T
  obtain ⟨d,a,b,c,_⟩ := gapBound (m:=2)
    (physicalGap (unitTape (Event.path k x)) (Event.path k r) T g () u) l h
  have e : T+g = C+v.lag := by unfold g; omega
  rw [e] at a
  by_contra! short
  have s := size_mono (show g ≤ 8 by omega)
  have f := size_mono (show v.lag ≤ g by omega)
  change size g ≤ 256 at s
  have hit := tr.2.1
  obtain ⟨q,ql,qh,reach⟩ := primaryReach k r (B:=C) (u:=C+v.lag) (by omega)
  rw [Nat.add_sub_cancel_left] at qh reach
  simp only [FrameOf.atSite,unitTape,Geometry.orient,Bool.false_eq_true,if_false,
    Geometry.same] at a hit reach eq
  omega

#print axioms nine
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
