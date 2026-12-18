import Uniform2754ChainRadiusProofJointDominates
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint

def libraryTable (W : Library) (n : ℕ) (d : Fin 4) (l : Mask)
    (s b A : ℕ) (R : Mask → ℕ → ℕ → ℕ → ℚ) (p t : ℕ) : Channel :=
  fun a D k => ∑ v : Mask, ∑ j ∈ range (n+1),
    let z := neutral n d s 0 b A p t j
    atRank t (fun y => R v p y j)
      z.ctx n (W.P n d (n-b) l) (W.T n d z.limit v) a D k

theorem libraryEnvelope (W : Library) (ready : W.Ready) (lo : 3 ≤ n) (hi : n ≤ 28)
    {l : Mask} (hl : l ∈ Bands.first d) (u s b A : ℕ)
    (R : Mask → ℕ → ℕ → ℕ → ℚ)
    (M : Table n d l s 0 b A)
    (p t : ℕ) (hp : s+p ≤ n) (ht : t ≤ p)
    (rank : ∀ v y, y ≤ p → ∀ j ≤ n, rankPrice u v s p y j ≤ R v p y j)
    (a : Bool) {D : ℕ} (hD : D ≤ n) (k : ℕ) :
    sharedTable n u d l s 0 b A M p t a D k ≤
      libraryTable W n d l s b A R p t a D k := by
  let y := if a then t else t-1
  have hy : y ≤ p := by unfold y; split <;> omega
  obtain ⟨g,S,dom,hg,hs,hy'⟩ := synthetic hp hy
  refine sum_le_sum fun v _ => sum_le_sum fun j hj => ?_
  have pos : 0 ≤ rankPrice u v s p y j := by
    rw [←hg,←hs,←hy']
    exact rankNN u v S dom j
  have regularBound := regular W ready lo hi hl s b A p t j v (M v p t j) hD k
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans regularBound) pos).trans
    (mul_le_mul_of_nonneg_right (rank v y hy j (Nat.le_of_lt_succ (mem_range.mp hj)))
      ((abs_nonneg _).trans regularBound))

#print axioms libraryEnvelope
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
