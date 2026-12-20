import Uniform2754IncompletePrefixSingleUse
import Uniform2754IncompletePrefixDegreeOrder
import Uniform2754IncompletePrefixDegreeReplay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem.Layout

def siteBound (L h c : ℕ) (b : ℕ → Spot → ℚ) (y : ℤ) :=
  Grouped.ceiling ⟨h,L,y,[]⟩ b c

theorem degreePair (m q L h c e : ℕ) {b : ℕ → Spot → ℚ} (nn : ∀ i z, 0 ≤ b i z)
    (y : ℤ) (u v : List Spot) (nd : (u++v).Nodup) :
    billPairs m q (singleUse fun o => degreeCost L h c b o e) y (u,v) ≤
      levelTrail m (siteBound L h c b y) (targetDegree e) (u++v) 0 := by
  let B := siteBound L h c b y
  have hb (z) : 0 ≤ B z := Grouped.ceilingNN _ nn _ _
  refine singlePair m q _ y u v nd (levelNN _ _ _ hb (targetNN e) _ _) ?_
  intro s hs empty age
  subst s
  let o := built y (u,v) ∅
  have perm : (finalSpots o).Perm (u++v) := by
    have eq : GapEdges.survivors (u++v) ∅ = u++v := by
      simp [GapEdges.survivors,GapEdges.sources]
    rw [←eq]
    exact (mem_filter.mp hs).2.2
  have bits : o.pattern.bits = 0 := by simp [o,built,returnCode]
  change degreeCost L h c b o e ≤ levelTrail m B (targetDegree e) (u++v) 0
  rw [degreeCost,bits,pow_zero,one_mul,levelTrail,if_pos age,←degreePerm B _ perm]
  exact reuseTrail hb c o.pattern.degree e (finalSpots o) c 0 (by simp [finalSpots])

#print axioms degreePair
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
