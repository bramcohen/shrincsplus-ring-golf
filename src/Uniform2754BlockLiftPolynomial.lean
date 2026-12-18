import Uniform2754BlockLiftRank

namespace Alias29.U2754.BlockLift
open Finset
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 3500
open scoped Classical

open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Polynomial

def center (q p : Pattern) (t : Word) : Polynomial ℕ :=
  C (b (q++p) t) * X + C (exits q.length p t)
def arrivals (f : ℕ) (p : Pattern) (t : Word) : Polynomial ℕ :=
  (C (y 0 p t) * X + C (x 0 p t))^f
theorem rank_exact (q p : Pattern) (t : Word) (quiet : ∀ s ∈ q, s.1 = false)
    (H k f : ℕ) :
    kept H k f (C (outside q p)) (center q p t) (arrivals f (q++p) t) +
    dropped H k f (C (outside q p)) (center q p t) (arrivals f (q++p) t) =
      rankPoly (q++p) t k f := by
  rw [split_mass,rankPoly,prefix_mass q p t quiet,map_add]
  unfold center arrivals
  rw [add_left_comm]
theorem rank_below (q p : Pattern) (t : Word) (quiet : ∀ s ∈ q, s.1 = false)
    (H k f : ℕ) (e : k+f < H) :
    kept H k f (C (outside q p)) (center q p t) (arrivals f (q++p) t) =
      rankPoly (q++p) t k f := by
  rw [below H k f _ _ _ e,rankPoly,prefix_mass q p t quiet,map_add]
  unfold center arrivals
  rw [add_left_comm]
theorem rank_coeff_le (q p : Pattern) (t : Word) (quiet : ∀ s ∈ q, s.1 = false)
    (H k f j : ℕ) :
    (kept H k f (C (outside q p)) (center q p t) (arrivals f (q++p) t)).coeff j ≤
      (rankPoly (q++p) t k f).coeff j := by
  rw [←rank_exact q p t quiet H,Polynomial.coeff_add]
  exact Nat.le_add_right _ _
#print axioms rank_exact
#print axioms rank_below
#print axioms rank_coeff_le

end
end Alias29.U2754.BlockLift

