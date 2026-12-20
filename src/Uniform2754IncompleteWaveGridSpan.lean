import Uniform2754IncompleteWaveWidthPrice
import Uniform2754IncompleteWaveGrid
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
theorem gridSpan {inner : Bool} {d u : ℕ} {z x : ℤ} (lo : 2+inner.toNat ≤ d)
    (hi : d ≤ 8) (mem : z ∈ grid inner d) (eq : gridSite inner d z = (u,x)) :
    (u = d-1 ∧ gridStart inner d / 2 ≤ x ∧ x < gridStart inner d / 2 + ↑(edgeCount inner d)) ∨
    (u = d ∧ gridStart inner d + 1 ≤ x ∧ x < gridStart inner d + 1 + ↑(middleCount inner d) ∧ x ≠ 0) := by
  unfold gridSite at eq
  split at eq
  · left
    cases inner <;> simp at lo <;> interval_cases d <;>
      norm_num [gridStart,gridEnd,grid,size,edgeCount] at * <;> omega
  right
  cases inner <;> simp at lo <;> interval_cases d <;>
    norm_num [gridStart,gridEnd,grid,size,middleCount] at * <;> omega

#print axioms gridSpan
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
