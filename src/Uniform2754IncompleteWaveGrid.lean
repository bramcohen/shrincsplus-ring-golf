import Uniform2754IncompleteWaveRated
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
def gridStart (inner : Bool) (d : ℕ) : ℤ := if inner then size (d-1) else 0
def gridEnd (inner : Bool) (d : ℕ) : ℤ := gridStart inner d + ↑(2^(d-1-inner.toNat) : ℕ)
def grid (inner : Bool) (d : ℕ) := Icc (gridStart inner d) (gridEnd inner d)

def gridSite (inner : Bool) (d : ℕ) (z : ℤ) : ℕ × ℤ :=
  if z = gridStart inner d ∨ z = gridEnd inner d then (d-1,z/2) else (d,z)

theorem gridSize (inner : Bool) (d : ℕ) :
    (grid inner d).card = 1 + 2^(d-1-inner.toNat) := by
  rw [grid,Int.card_Icc,gridEnd]
  generalize (2^(d-1-inner.toNat) : ℕ) = q
  omega

theorem innerRange {i : ℕ} {x : ℤ} (time : horizon true h) (hi : i < h)
    (lo : 2 ≤ i) (hit : hits true h i x) :
    size i ≤ 2*x ∧ 4*x ≤ 3*size i := by
  have hh : h = 10 := by simpa [horizon] using time
  subst h
  obtain ⟨z,m,c⟩ := hit
  interval_cases i <;>
    norm_num [segment,leftEdge,spanUnits,stretch,FrameOf.covers,size] at m c ⊢ <;> omega

theorem gridMem {inner : Bool} {d i : ℕ} {x : ℤ} {a : Fin n}
    (time : horizon inner h) (hit : present f p t inner h i x a)
    (low : 2+inner.toNat ≤ d) (top : d ≤ 8) (eq : tier inner i x = d) :
    ∃ z ∈ grid inner d, gridSite inner d z = (i,x) := by
  have pos := hit.2.1.1
  have hi : inner.toNat < i := by
    by_contra! ha
    rw [tier,if_pos ha] at eq
    omega
  rw [tier,if_neg (not_le.mpr hi)] at eq
  have sides : if inner then size i ≤ 2*x ∧ 4*x ≤ 3*size i else 2*x ≤ size i := by
    cases inner
    · exact hitsHalf time hit.1 hit.2.2
    exact innerRange time hit.1 (by change 1 < i at hi; omega) hit.2.2
  have bound : i ≤ 8 := by split at eq <;> omega
  split at eq
  · subst d
    refine ⟨2*x,?_,?_⟩ <;>
      cases inner <;> interval_cases i <;>
      norm_num [grid,gridSite,gridEnd,gridStart,size,edge] at * <;>
      omega
  subst d
  refine ⟨x,?_,?_⟩ <;>
    cases inner <;> interval_cases i <;>
    norm_num [grid,gridSite,gridEnd,gridStart,size,edge] at * <;>
    omega

#print axioms gridSize
#print axioms gridMem
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
