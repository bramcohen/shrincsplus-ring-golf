import Uniform2754ChainRepairGapGeometry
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
def dist (y : ℤ) := min y (1024-y)
def raw (t : Tile) : ℚ :=
  if t.1=10 ∧ dist t.2<512 then (1/2:ℚ)^(1+Nat.log2 (2*(dist t.2).toNat+1)) else 0

def aliasFee (z : Tile) := min (raw z) (1/24)
theorem aliasNN (z : Tile) : 0 ≤ aliasFee z := by
  unfold aliasFee raw
  split <;> exact le_min (by positivity) (by norm_num)

theorem clip {H : Type} {f : FrameOf} {p : Tapes H} {t i j : ℕ} {x y : ℤ} {a : H}
    (u : f.marker p t i x a) (v : f.marker p t j y a)
    (l : i < j) (h : j≤10) :
    charge (i,x) ≤ edge (i,x)*aliasFee (j,y) := by
  obtain ⟨e,g⟩ := side u v l h
  have sm := size_pos (9-i)
  have bound : dist y<512 ∧ (dist y).toNat < 2^(9-i) := by
    have z : dist y<512 ∧ dist y < size (9-i) := by unfold dist;omega
    refine ⟨z.1,?_⟩
    have k : ((dist y).toNat:ℤ) < size (9-i) := by omega
    unfold size at k
    exact_mod_cast k
  refine paired u v l h _ ?_
  unfold raw charge
  simp only [if_pos (show j=10 ∧ dist y<512 from ⟨e,bound.1⟩)]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  have lg : Nat.log2 (2*(dist y).toNat+1)<10-i := by
    rw [Nat.log2_lt (by omega),show 10-i=9-i+1 by omega,pow_succ]
    omega
  omega
#print axioms clip
end GapEdges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

