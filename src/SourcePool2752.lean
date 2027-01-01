import SourceNatural2752
import SourceWidthShare2752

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
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Retain2752.FoldFees (terminalNat topNat rootUnit rootNat stateCode move move_eq
  lastFour startThree)
open RetainBatch2752 (Batch value scale_eq append_eq radix_eq)

/-! SourceLean2752.md, Pool the three widths after stage two. -/
def poolWeight (t : Fin 28) (k i j : Fin 3) :=
  widthAtom k * Load.pooled k.val (t.val+1) *
    rootUnit i (t.val+1) * rootUnit j (t.val+1)

def pooledStart (t : Fin 28) : Batch Marked :=
  let f := fun k i j => RetainBatch2752.scale (poolWeight t k i j) (startThree k (t.val+1))
  RetainBatch2752.radix stateCode 23 (f 0 1 2 ++ f 1 0 2 ++ f 2 0 1)

def pooledEnd (t : Fin 28) := move shelf 0 (t.val+1) 4 (pooledStart t)

def pooledRead (t : Fin 28) (d : Fin 4) :=
  value (terminalNat shelf HistU16B8N1.catalogue (Event.width 0) (t.val+1) d) (pooledEnd t)

theorem pooledRead_eq (t : Fin 28) (d : Fin 4) :
    pooledRead t d =
      poolWeight t 0 1 2 * rootNat 0 (t.val+1) d +
      poolWeight t 1 0 2 * rootNat 1 (t.val+1) d +
      poolWeight t 2 0 1 * rootNat 2 (t.val+1) d := by
  simp only [pooledRead,pooledEnd,move_eq,pooledStart,radix_eq,append_eq,scale_eq,lastFour]

def pooledNat (t : Fin 28) := ∑ d : Fin 4, pooledRead t d

theorem pooledNat_eq (t : Fin 28) : pooledNat t = directNat t := by
  simp only [pooledNat,pooledRead_eq,Finset.sum_add_distrib,← Finset.mul_sum]
  unfold poolWeight directNat topNat widthTotal
  ring

def PooledChecks : Prop := ∀ t : Fin 28, 3 ≤ t.val+1 →
  pooledNat t * 2^512 ≤ directLimit t * directDen t

theorem retain_pooled (h : PooledChecks) (walk : WalkChecks) :
    (∑ i : Fin 26, retainedAt i) ≤ 1136 + 123/1000 := by
  refine retain_checked ?_ walk
  intro t ht
  rw [← pooledNat_eq]
  exact h t ht

#print axioms pooledRead_eq
#print axioms pooledNat_eq
#print axioms retain_pooled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
