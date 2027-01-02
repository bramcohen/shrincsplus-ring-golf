import SourceRoots2752
import SourceTargets2752
import SourceContentProof2752

/-! SourceLean2752.md, Prefix with no rounding of intermediate states. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
open Finset Contacts Cover Batch Paths
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Retain2752 (commonPairRow)
open Radius.Reuse.Later.Walk2752
open Radius.Reuse.Later.Walk2752.Source2752
open RetainRefinedCaps2752 (widthTicks)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Retain2752.FoldFees (topNat rootUnit rootUnit_pos sourceRow source_sum sourceRow_le)
open Terminal (sixRows tables)

def directNat (t : Fin 28) :=
  let U := fun k => rootUnit k (t.val+1)
  topNat t 0 * U 1 * U 2 + topNat t 1 * U 0 * U 2 + topNat t 2 * U 0 * U 1

def directDen (t : Fin 28) :=
  let U := fun k => rootUnit k (t.val+1)
  widthDen * U 0 * U 1 * U 2

theorem combine_three (a b c d x y z : ℕ) (hd : 0 < d)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (a : ℚ) / ((d*x : ℕ) : ℚ) + (b : ℚ) / ((d*y : ℕ) : ℚ) +
      (c : ℚ) / ((d*z : ℕ) : ℚ) =
      ((a*y*z + b*x*z + c*x*y : ℕ) : ℚ) / ((d*x*y*z : ℕ) : ℚ) := by
  push_cast
  field_simp
  <;> ring

theorem directDen_pos (t : Fin 28) : 0 < directDen t := by
  have hd : 0 < widthDen := by unfold widthDen; positivity
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd (rootUnit_pos _ _)) (rootUnit_pos _ _))
    (rootUnit_pos _ _)

theorem direct_eq (t : Fin 28) : sourceRow t = (directNat t : ℚ) / directDen t := by
  rw [source_sum,Fin.sum_univ_three]
  exact combine_three _ _ _ widthDen _ _ _ (by unfold widthDen; positivity)
    (rootUnit_pos _ _) (rootUnit_pos _ _) (rootUnit_pos _ _)

def DirectChecks : Prop := ∀ t : Fin 28, 3 ≤ t.val+1 →
  directNat t * 2^512 ≤ directLimit t * directDen t

def WalkChecks : Prop := ∀ t : Fin 28, 6 ≤ t.val+1 → ∀ i : Fin 3,
  RetainPacked2752.Content.scoreContent (setup (sourceCuts t) t i) sixRows (tables (t.val+1))
    ≤ firstLimit t i

theorem direct_checked (h : DirectChecks) : DirectNumerators := by
  intro t ht
  refine (sourceRow_le t ht).trans ?_
  have hd := directDen_pos t
  rw [direct_eq,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h t ht

theorem walk_checked (h : WalkChecks) : WalkNumerators := by
  intro t ht i
  rw [← FixedUnit.content_score (sourceCuts t) t i]
  exact h t ht i

theorem retain_checked (direct : DirectChecks) (walk : WalkChecks) :
    (∑ i : Fin 26, retainedAt i) ≤ 1136 + 123/1000 :=
  retain_of_numerators (direct_checked direct) (walk_checked walk)

#print axioms combine_three
#print axioms directDen_pos
#print axioms direct_eq
#print axioms direct_checked
#print axioms walk_checked
#print axioms retain_checked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
