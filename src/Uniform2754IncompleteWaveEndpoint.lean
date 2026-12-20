import Uniform2754IncompleteWavePhysicalStock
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
variable {inner : Bool} {i : ℕ} {x : ℤ} {a : Fin n}

theorem rightmost (time : horizon inner h) (hi : i < h)
    (hit : hits inner h i (size i)) : inner = true ∧ i = 0 := by
  cases inner
  · have b := hitsHalf time hi hit
    have pos := size_pos i
    omega
  have hh : h = 10 := by simpa [horizon] using time
  subst h
  obtain ⟨z,m,c⟩ := hit
  interval_cases i <;>
    norm_num [segment,leftEdge,spanUnits,stretch,FrameOf.covers,size] at m c ⊢ <;> omega

theorem presentEdge (time : horizon inner h) (u : present f p t inner h i x a) :
    x < size i ∨ i = 0 := by
  rcases u.2.1.2.1.eq_or_lt with e | lt
  · subst x
    exact Or.inr (rightmost time u.1 u.2.2).2
  exact Or.inl lt

#print axioms presentEdge
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
