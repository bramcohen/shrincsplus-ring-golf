import Uniform2754IncompletePrefixFlagTrail
import Uniform2754IncompletePrefixSideReplay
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
variable (D : Cover.Band Spot) (tiles : Finset Spot) (g stop : ℤ)
    (F G : Spot → ℚ) (f : Flags → ℚ)

def flagReplay : ℕ → ℤ → ℤ → Flags → ℚ
  | 0,_,r,a => if r = stop then f a else 0
  | n+1,l,r,a => (if r = stop then f a else 0) +
      ∑ z ∈ tiles.filter (fun z => D.reaches g r z ∧ l < D.left z),
        (F z * flagReplay n (r+g) (D.right z) a +
          if edgeFlag z ∈ a then 0 else G z * flagReplay n (r+g) (D.right z) (insert (edgeFlag z) a))

theorem flagRoutes (hF : ∀ z, 0 ≤ F z) (hG : ∀ z, 0 ≤ G z) (hf : ∀ i, 0 ≤ f i)
    (n : ℕ) (l r : ℤ) (i : Flags) :
    ∑ xs ∈ routes D tiles g stop n l r, flagTrail F G f xs i ≤
      flagReplay D tiles g stop F G f n l r i := by
  have nn (i) (xs) := flagTrailNN hF hG hf xs i
  have add (i) (A C : Finset (List Spot)) :
      ∑ xs ∈ A ∪ C, flagTrail F G f xs i ≤
        ∑ xs ∈ A, flagTrail F G f xs i + ∑ xs ∈ C, flagTrail F G f xs i := by
    rw [←sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun xs _ => nn i xs)
  induction n generalizing l r i with
  | zero => by_cases e : r = stop <;> simp [routes,flagReplay,e,flagTrail]
  | succ n ih =>
    rw [routes,flagReplay]
    refine (add i _ _).trans (add_le_add ?_ ?_)
    · by_cases e : r = stop <;> simp [e,flagTrail]
    refine (unionBound _ _ (nn i)).trans (sum_le_sum fun z _ => ?_)
    refine (imageBound _ _ (nn i)).trans ?_
    simp only [flagTrail,sum_add_distrib,←mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left (ih _ _ _) (hF z)) ?_
    by_cases used : edgeFlag z ∈ i
    · simp [used]
    simp only [used,if_false,←mul_sum]
    exact mul_le_mul_of_nonneg_left (ih _ _ _) (hG z)

#print axioms flagRoutes
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
