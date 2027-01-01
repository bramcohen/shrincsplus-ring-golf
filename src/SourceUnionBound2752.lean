import SourcePackedCost2752
import SourceWalkUnion2752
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
open Terminal (sixRows tables refinedCap refinedSum)
open RetainPacked2752.Content (unionScore unionScore_eq)
open Capped (grid validated)
open FixedUnit (positive_unit)

def walkUnit (t : Fin 28) (i : Fin 3) := populationUnit gridUnit i (t.val+1) 1

def walkDen (t : Fin 28) :=
  widthDen * walkUnit t 0 * walkUnit t 1 * walkUnit t 2

def across (t : Fin 28) (i : Fin 3) :=
  let w := fun j k => widthAtom i * Load.pooled i.val (t.val+1) * walkUnit t j * walkUnit t k
  if i = 0 then w 1 2 else if i = 1 then w 0 2 else w 0 1

def walkNat (t : Fin 28) :=
  unionScore (t.val+1) sixRows (tables (t.val+1)) (across t) (setup (sourceCuts t) t)

theorem walkNat_eq (t : Fin 28) :
    (∑ i, Radius.Reuse.Later.Walk2752.widthCost (sourceCuts t) t i) =
      (walkNat t : ℚ) / walkDen t := by
  rw [Fin.sum_univ_three,FixedUnit.width_eq,FixedUnit.width_eq,FixedUnit.width_eq,
    combine_three _ _ _ widthDen _ _ _ (by unfold widthDen; positivity)
      (positive_unit _ _) (positive_unit _ _) (positive_unit _ _),
    walkNat,unionScore_eq _ _ _ _ _ (fun i => rfl)]
  simp only [FixedUnit.content_score,widthTotal,walkDen,walkUnit,across,
    show (1 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide,↓reduceIte]
  push_cast
  ring

def UnionChecks : Prop := ∀ t : Fin 28, 6 ≤ t.val+1 →
  walkNat t * 10^9 ≤ RetainRefinedCaps2752.ticks (t.val+1) * walkDen t

theorem union_joined (rows : UnionChecks) (t : Fin 28) (ht : 6 ≤ t.val+1) :
    joined t ≤ refinedCap t := by
  have structural : joined t ≤ ∑ p ∈ range 8, subtotal grid (sourceCuts t) t p := by
    by_cases low : t.val ≤ 18
    · rw [sourceCuts,if_pos low]
      exact (joined_eq_sum t (by omega) low).le
    rw [Sources.joined_large t (by omega)]
    exact entire grid (sourceCuts t) t (flightUpper grid validated _ t
      (check_grid (sourceCuts t) t) (ready_grid (sourceCuts t) t))
  rw [splitWidths _ _ (by omega),walkNat_eq] at structural
  refine structural.trans ?_
  have hd : 0 < walkDen t :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (show 0 < widthDen by unfold widthDen; positivity)
      (positive_unit _ _)) (positive_unit _ _)) (positive_unit _ _)
  rw [refinedCap,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast rows t ht

theorem union_walk (rows : UnionChecks) :
    dutyPrice (naturalDeck gridUnit) ≤ 117578906 / 10^6 := by
  refine measuredBound.trans (le_trans (b := ∑ t, refinedCap t) (sum_le_sum ?_) ?_)
  · intro t _
    by_cases h : t.val+1 ≤ 2
    · simp only [measured,forwardRate,if_pos h,mul_zero,sum_const_zero,zero_mul]
      unfold refinedCap
      positivity
    by_cases hi : 6 ≤ t.val+1
    · exact (joinedBound t).trans (union_joined rows t hi)
    have small : t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases small with rfl | rfl | rfl
    · exact paidThree.trans (by decide +kernel)
    · exact paidFourOnce.trans (by decide +kernel)
    · exact FiveCandidate.paidFive.trans (by decide +kernel)
  · rw [refinedSum]
    norm_num

theorem retain_union (direct : PackedChecks) (walk : UnionChecks) :
    (∑ i : Fin 26, retainedAt i) ≤ 1136 + 123/1000 := by
  refine retainOfCommon (fun t ht => le_trans ?_ (direct_budget t)) (union_walk walk)
  refine direct_checked ?_ t ht
  intro l hl
  rw [← pooledNat_eq,← jointNat_eq,← packedNat_eq]
  exact direct l hl

#print axioms walkNat_eq
#print axioms union_joined
#print axioms union_walk
#print axioms retain_union
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
