import Uniform2754ChainRepairGapPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace GapEdges
variable {H : Type} {f : FrameOf} {p : Tapes H} {t i j : ℕ} {x y : ℤ} {a : H}

theorem side (u : f.marker p t i x a) (v : f.marker p t j y a)
    (l : i < j) (h : j≤10) :
    j=10 ∧ ((x=0 ∧ 512<y ∧ 1024-y<size (9-i)) ∨
      (x=size i ∧ y<512 ∧ y<size (9-i))) := by
  obtain ⟨e,g⟩ := reuse u v l h
  refine ⟨e,?_⟩
  obtain ⟨d,rfl⟩ : ∃ d, j=i+(d+1) := ⟨j-i-1,by omega⟩
  have ed : 9-i=d := by omega
  rw [ed]
  obtain ⟨z,lo,hi,c⟩ := Geometry.lift (FrameOf.advanceSite u.2.2 (d+1))
  have g1 := v.1
  have g2 := v.2.1
  rw [e] at g2
  change y ≤ 1024 at g2
  have eq : Geometry.same z (1024+y) := Eq.trans c v.2.2
  unfold Geometry.same at eq
  have sm := size_mono (show d≤9 by omega)
  change size d ≤ 512 at sm
  rcases g with q|q
  · rw [q,mul_zero] at lo hi
    left
    omega
  rw [q,←splitSize,e] at lo hi
  change 1024-size d ≤ z at lo
  change z<1024+size d at hi
  right
  exact ⟨q,by omega,by omega⟩

def charge (z : Tile) := (1/2:ℚ)^(10-z.1)
/-- The reciprocal of the return charge, equal to the half-width at height 11. -/
def span (z : Tile) : ℚ := (size (10-z.1) : ℚ)
def edge (z : Tile) :=
  if z.1<10 ∧ (z.2=0 ∨ z.2=size z.1) then max 1 (24/span z) else 1

theorem edgePos (z : Tile) : 1 ≤ edge z := by unfold edge;split;exact le_max_left ..;exact le_rfl

theorem paired (u : f.marker p t i x a) (v : f.marker p t j y a)
    (l : i < j) (h : j≤10) (rate : ℚ) (bound : charge (i,x) ≤ rate) :
    charge (i,x) ≤ edge (i,x) * min rate (1/24) := by
  have s := (reuse u v l h).2
  have h1 := edgePos (i,x)
  have hp : 0 ≤ charge (i,x) := by unfold charge; positivity
  rw [mul_min_of_nonneg _ _ (by linarith : 0 ≤ edge (i,x))]
  apply le_min
  · exact bound.trans (le_mul_of_one_le_left (hp.trans bound) h1)
  have hg : edge (i,x) ≥ 24 / span (i,x) := by
    simp only [edge,if_pos (show i<10 ∧ (x=0 ∨ x=size i) from ⟨by omega,s⟩)]
    exact le_max_right ..
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hg (by norm_num : (0:ℚ) ≤ 1/24))
  simp only [charge,span,size,Int.cast_pow,Int.cast_ofNat,div_pow,one_pow]
  exact le_of_eq (by ring)
#print axioms side
#print axioms paired
end GapEdges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

