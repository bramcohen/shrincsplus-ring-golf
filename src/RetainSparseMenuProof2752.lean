import RetainSparseMenu2752
import RetainFeeNumeratorProof2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

open Reentry.Partial Reentry.Partial.Flex
open PhysicalSum.ChainRim.Duty.LatePair.Joint
namespace Terminal
open WideFinal
open RetainPacked2752 (binom narrowSide wideSide)

theorem binom_eq (h r : ℕ) : binom h r = h.choose r := by
  rw [binom, descend_eq, fact_eq, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

theorem sparse_eq (q p y s r : ℕ) (b : Region) (left right : ℕ → Bool)
    (hl : ∀ n, left n = true ↔ b.left n) (hr : ∀ n, right n = true ↔ b.right n)
    (F G : RetainPacked2752.Panel) :
    RetainPacked2752.sparse q p y s r left right F G = sparseFast q p y s r b F G := by
  simp only [RetainPacked2752.sparse, sparseFast, packedAdd, addRange_eq, sumTo_eq,
    binom_eq, descend_eq, leftWeight, rightWeight, hl, hr]
  <;> rfl

theorem menu_eq (q p y s : ℕ) (F G : Bool → RetainPacked2752.Panel) :
    RetainPacked2752.menu q p y s F G =
      ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,
        sumTo (fun r => sparseFast q p y s r b (F b.high) (G b.high)) (q+1) := by
  have short (r : ℕ) := sparse_eq q p y s r .short narrowSide narrowSide
    (fun n => by simp [narrowSide, Region.left]) (fun n => by simp [narrowSide, Region.right])
    (F false) (G false)
  have early (r : ℕ) := sparse_eq q p y s r .early wideSide (fun _ => true)
    (fun n => by simp [wideSide, Region.left]) (fun n => by simp [Region.right])
    (F true) (G true)
  have late (r : ℕ) := sparse_eq q p y s r .late narrowSide wideSide
    (fun n => by simp [narrowSide, Region.left]) (fun n => by simp [wideSide, Region.right])
    (F true) (G true)
  simp [RetainPacked2752.menu, packedAdd, addRange_eq, sumTo_eq, short, early, late, Region.high]

end Terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
