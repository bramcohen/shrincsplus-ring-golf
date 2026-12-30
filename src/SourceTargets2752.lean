import SourceWalkReceipt2752
import Uniform2752RetainAssembly

/-! SourceLean2752.md, Telescoping to equality and eliminating the budget table. -/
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

def firstLimit (t : Fin 28) (i : Fin 3) :=
  widthTicks (t.val+1) i * (widthDen * populationUnit gridUnit i (t.val+1) 1) /
    (10^9 * (widthAtom i * Load.pooled i.val (t.val+1)))

theorem first_budget (t : Fin 28) (i : Fin 3) : FixedUnit.Budget t i (firstLimit t i) := by
  unfold FixedUnit.Budget widthTotal
  rw [mul_comm,← mul_assoc,mul_comm _ (firstLimit t i)]
  exact Nat.div_mul_le_self _ _

def directLimit (t : Fin 28) : ℕ := pairTicks.getD t.val 0 * 2^512 / 10^6

theorem direct_budget (t : Fin 28) :
    (directLimit t : ℚ) / 2^512 ≤ pairCap t := by
  unfold pairCap
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h : directLimit t * 10^6 ≤ pairTicks.getD t.val 0 * 2^512 :=
    Nat.div_mul_le_self _ _
  exact_mod_cast h

def WalkNumerators : Prop := ∀ t : Fin 28, 6 ≤ t.val+1 → ∀ i,
  FixedUnit.total i (t.val+1) (sourceCuts t i t).1 (sourceCuts t i t).2 ≤ firstLimit t i

def DirectNumerators : Prop := ∀ t : Fin 28, 3 ≤ t.val+1 →
  commonPairRow t ≤ (directLimit t : ℚ) / 2^512

theorem retain_of_numerators (direct : DirectNumerators) (walk : WalkNumerators) :
    (∑ i : Fin 26, retainedAt i) ≤ 1136 + 123/1000 :=
  retainOfCommon (fun t ht => (direct t ht).trans (direct_budget t))
    (source_walk (FixedUnit.receipts firstLimit walk (fun t _ => first_budget t)))

#print axioms first_budget
#print axioms direct_budget
#print axioms retain_of_numerators
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
