import Uniform2754IncompletePrefixDegreeTrail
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
    (m : ℕ) (B : Spot → ℚ) (f : ℕ → ℚ)

def degreeReplay : ℕ → ℤ → ℤ → ℕ → ℚ
  | 0,_,r,i => if r = stop then f i else 0
  | n+1,l,r,i => (if r = stop then f i else 0) +
      ∑ z ∈ tiles.filter (fun z => D.reaches g r z ∧ l < D.left z),
        if m ≤ z.1 then degreeReplay n (r+g) (D.right z) (i+1) +
          B z * degreeReplay n (r+g) (D.right z) i else 0

def levelTrail (l : List Spot) (i : ℕ) :=
  if ∀ z ∈ l, m ≤ z.1 then degreeTrail B f l i else 0

theorem levelNN (hb : ∀ z, 0 ≤ B z) (hf : ∀ i, 0 ≤ f i) (l : List Spot) (i : ℕ) :
    0 ≤ levelTrail m B f l i := by
  unfold levelTrail
  split
  · exact degreeTrailNN hb hf _ _
  exact le_rfl

theorem levelCons (z : Spot) (l : List Spot) (i : ℕ) :
    levelTrail m B f (z::l) i =
      if m ≤ z.1 then levelTrail m B f l (i+1) + B z * levelTrail m B f l i else 0 := by
  by_cases a : m ≤ z.1
  · simp [levelTrail,degreeTrail,a]
    split <;> simp_all
  simp [levelTrail,a]

theorem degreeRoutes (hb : ∀ z, 0 ≤ B z) (hf : ∀ i, 0 ≤ f i) (n : ℕ) (l r : ℤ) (i : ℕ) :
    ∑ xs ∈ routes D tiles g stop n l r, levelTrail m B f xs i ≤
      degreeReplay D tiles g stop m B f n l r i := by
  have nn (i) (xs) := levelNN m B f hb hf xs i
  have add (i) (A C : Finset (List Spot)) :
      ∑ xs ∈ A ∪ C, levelTrail m B f xs i ≤
        ∑ xs ∈ A, levelTrail m B f xs i + ∑ xs ∈ C, levelTrail m B f xs i := by
    rw [←sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun xs _ => nn i xs)
  induction n generalizing l r i with
  | zero => by_cases e : r = stop <;> simp [routes,degreeReplay,e,levelTrail,degreeTrail]
  | succ n ih =>
    rw [routes,degreeReplay]
    refine (add i _ _).trans (add_le_add ?_ ?_)
    · by_cases e : r = stop <;> simp [e,levelTrail,degreeTrail]
    refine (unionBound _ _ (nn i)).trans (sum_le_sum fun z _ => ?_)
    refine (imageBound _ _ (nn i)).trans ?_
    by_cases a : m ≤ z.1
    · simp only [levelCons,a,if_true,sum_add_distrib,←mul_sum]
      exact add_le_add (ih _ _ _) (mul_le_mul_of_nonneg_left (ih _ _ _) (hb z))
    simp [levelCons,a]

#print axioms degreeRoutes
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
