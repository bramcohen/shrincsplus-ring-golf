import Uniform2754IncompletePrefixUnionBound
import Uniform2754IncompletePrefixRoutes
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
variable (D : Cover.Band Spot) (tiles : Finset Spot) (g stop : ℤ) (p : Spot → ℚ)

def sideReplay : ℕ → ℤ → ℤ → ℚ
  | 0,_,r => if r = stop then 1 else 0
  | n+1,l,r => (if r = stop then 1 else 0) +
      ∑ z ∈ tiles.filter (fun z => D.reaches g r z ∧ l < D.left z),
        p z * sideReplay n (r+g) (D.right z)

def trailCost (xs : List Spot) := (xs.map p).prod

theorem trailNN (nn : ∀ z, 0 ≤ p z) (xs : List Spot) : 0 ≤ trailCost p xs := by
  apply List.prod_nonneg
  intro v hv
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hv
  exact nn z

theorem replaySide (nn : ∀ z, 0 ≤ p z) (n : ℕ) (l r : ℤ) :
    ∑ xs ∈ routes D tiles g stop n l r, trailCost p xs ≤ sideReplay D tiles g stop p n l r := by
  have add (A B : Finset (List Spot)) :
      ∑ xs ∈ A ∪ B, trailCost p xs ≤
        ∑ xs ∈ A, trailCost p xs + ∑ xs ∈ B, trailCost p xs := by
    rw [←sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun xs _ => trailNN p nn xs)
  induction n generalizing l r with
  | zero => by_cases e : r = stop <;> simp [routes,sideReplay,e,trailCost]
  | succ n ih =>
    rw [routes,sideReplay]
    refine (add _ _).trans (add_le_add ?_ ?_)
    · by_cases e : r = stop <;> simp [e,trailCost]
    refine (unionBound _ _ (trailNN p nn)).trans (sum_le_sum fun z _ => ?_)
    refine (imageBound _ _ (trailNN p nn)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih _ _) (nn z))
    simp only [mul_sum,trailCost,List.map_cons,List.prod_cons,le_refl]

#print axioms replaySide
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
