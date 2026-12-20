import Uniform2754IncompleteWaveWindow
import Alias29CoverAlias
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
variable {i j : ℕ} {x y : ℤ} {a : Fin n}

theorem noLaterHalf (u : f.marker p t i x a) (v : f.marker p t j y a)
    (l : i < j) (h : j ≤ 10) (left : 2*x ≤ size i) (right : 2*y ≤ size j) : False := by
  obtain ⟨d,rfl⟩ : ∃ d, j = i+(d+1) := ⟨j-i-1,by omega⟩
  obtain ⟨z,w,lo,_,_,hi⟩ := enclosure (FrameOf.advanceSite u.2.2 (d+1)) u.1 u.2.1
    (size_pos i) (splitSize i d)
  have sz := size_mono h
  change size (i+(d+1)) ≤ 1024 at sz
  have pos := size_pos i
  have up := hi (by omega)
  exact altExclusion (a:=0) (b:=512) w (by omega) (by omega) ⟨y,v.1,by omega,v.2.2.symm⟩

theorem oneHalf (u : f.marker p t i x a) (v : f.marker p t j y a)
    (l : i ≤ 10) (h : j ≤ 10) (left : 2*x ≤ size i) (right : 2*y ≤ size j) :
    i = j ∧ x = y := by
  rcases lt_trichotomy i j with e | e | e
  · exact (noLaterHalf u v e h left right).elim
  · subst j
    exact ⟨rfl,Cover.sameTime u v l⟩
  exact (noLaterHalf v u e l right left).elim

#print axioms oneHalf
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
