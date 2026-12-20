import Uniform2754IncompleteWavePhysicalStock
import Alias29PinQuiet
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
variable {a w : Path} {i j k : ℕ} {x y : ℤ}

theorem zeroAlias (m : markAt a w i 0 1) :
    AliasSite (a.site (i+1)) (w.site (i+1)) := by
  have c : (Partial.frame w i).atSite 0 (a.site (i+1)) (1024+1) := m.2.2
  have b := Partial.origin w i
  cases e : (Partial.frame w i).reverse <;>
    simp [FrameOf.atSite,orient,e,size,AliasSite,Geometry.same] at c b ⊢ <;> omega

theorem nextCone (v : markAt a w (i+1+h) k y) (edge : y < size k ∨ k = 0) :
    ∃ z, size (h+1+k) ≤ z ∧ z ≤ 2*size (h+1+k) ∧
      (Partial.frame w i).atSite (h+1+k) (a.site (i+1+(h+1+k))) (1024+z) := by
  by_cases b : y < size k
  · exact nestedCone v b
  have e := edge.resolve_left b
  subst k
  have le : y ≤ 1 := v.2.1
  change ¬y < 1 at b
  rw [show y = 1 by omega] at v
  have al := zeroAlias v
  rw [show i+1+h+1 = i+1+(h+1+0) by omega] at al
  exact alternateCone al

theorem youngApart (m : markAt a w i j x) (l : j ≤ 8) (edge : x < size j ∨ j = 0)
    (v : markAt a w (i+1+h) k y) (other : y < size k ∨ k = 0) :
    9 ≤ h+1+k := by
  obtain ⟨z,d,e,r⟩ := nextCone v other
  have c := coexist (a:=a) (i:=i+1) m.2.2 r
  rcases laterMarker l m.1 m.2.1 d e c with ⟨a,b,_⟩ | ⟨a,_⟩ <;> omega

#print axioms youngApart
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
