import Uniform2754IncompleteRateMirror
import Uniform2754IncompleteStartThreshold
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
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout


def reverseThreshold (b : ℕ → Spot → ℚ) (c : ℕ) (u : Spot) := b c (reflectSpot u)

theorem reflectedCeiling (L y : ℤ) (h c : ℕ) (b : ℕ → Spot → ℚ) (u : Spot)
    (age : u.1 < 11) (nn : 0 ≤ b c u) :
    Grouped.ceiling ⟨h,L,y,[]⟩ b c u =
      Grouped.ceiling ⟨h,L,2048-y-L,[]⟩ (reverseThreshold b) c (reflectSpot u) := by
  have same : reverseThreshold b c (reflectSpot u) = b c u := by
    rw [reverseThreshold,reflect_twice]
  have hn : 0 ≤ reverseThreshold b c (reflectSpot u) := same.symm ▸ nn
  rw [ceilingByLayer _ _ _ _ _ _ nn,ceilingByLayer _ _ _ _ _ _ hn,same]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  rw [oppositeHits L y u i age]
  rfl

theorem reflectedBonus (L h c : ℕ) (p : ℚ) (y : ℤ) (b : ℕ → Spot → ℚ)
    (u : Spot) (age : u.1 < 11) (nn : 0 ≤ b c u) :
    scalarBonus L h c b p y u =
      scalarBonus L h c (reverseThreshold b) p (2048-y-L) (reflectSpot u) := by
  rw [scalarBonus,scalarBonus,reflectedCeiling _ _ _ _ _ _ age nn]

#print axioms reflectedBonus
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
