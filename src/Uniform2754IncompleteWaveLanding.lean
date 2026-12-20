import Uniform2754IncompleteWaveReturnOnly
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
variable {k : Fin 3} {B C d j : ℕ} {r x : Ticket} {w : Role} {y : ℤ}

def InBand (v : Role) := ∃ z : ℤ, 0 ≤ z ∧ z ≤ size v.lag ∧ Geometry.same v.offset (1024+z)

def Landing (k : Fin 3) (B : ℕ) (r x : Ticket) (v : Role) :=
  tracks k ((Event.path k r).site B) B v x ∧ B+v.lag ≤ 45 ∧ InBand v

theorem snapLanding (hi : B+d ≤ 45) (rng : 0 ≤ y ∧ y ≤ size d)
    (hit : (face k B r).atSite d ((Event.path k x).site (B+d)) (1024+y)) :
    Landing k B r x (snapshotRole k B d r x) := by
  refine ⟨⟨?_,snapshotVisit _ _⟩,hi,y,rng.1,rng.2,?_⟩
  · simp only [snapshotRole,(readBitsOk ..).1]
    omega
  simpa only [Geometry.same,snapshotRole,Int.emod_emod] using
    (show Geometry.same (Geometry.orient false ((Event.path k r).site B).val
      ((Event.path k x).site (B+d)).val d) (1024+y) from hit)

theorem markLanding (lo : B ≤ j) (hi : j+1+d ≤ 45)
    (m : Partial.markAt (Event.path k x) (Event.path k r) j d y) :
    Landing k B r x (snapshotRole k B (j+1-B+d) r x) := by
  obtain ⟨q,a,b,e⟩ := next (b:= !((Event.path k r).dir j)) lo (primaryReach k r lo)
  apply snapLanding (by omega) (interval (!(Event.path k r).dir j) a b m.1 m.2.1)
  rw [show B+(j+1-B+d)=j+1+d by omega]
  exact translate (u:=Sibling (Event.path k r) j) e m.2.2

theorem moveLanding (lo : B ≤ C) (h : Landing k C r x w) :
    Landing k B r x (snapshotRole k B (C-B+w.lag) r x) := by
  obtain ⟨tr,hi,y,l,u,v⟩ := h
  obtain ⟨q,a,b,e⟩ := primaryReach k r lo
  apply snapLanding (by omega) (interval false a b l u)
  rw [show B+(C-B+w.lag)=C+w.lag by omega]
  exact translate (u:=(Event.path k r).site C) e (Eq.trans tr.2.1 v)

#print axioms markLanding
#print axioms moveLanding
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
