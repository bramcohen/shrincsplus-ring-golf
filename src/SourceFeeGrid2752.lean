import SourceFeeTables2752
import Uniform2752RetainPairPrices

/-! SourceLean2752.md, Pay the assignment divisor exactly once. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.PackedRow.MenuDP
open Polynomial
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

namespace FoldFees

def bits (s p y : ℕ) := 64 + 5*s + 2*p + 8*y

def restored (N D s p y : ℕ) : ℚ :=
  (feeGrid N (D+11*p) (bits s p y) : ℚ) / 2^(bits s p y) * 2048^p

theorem restored_le (N D s p y : ℕ) :
    (N : ℚ) / 2^D ≤ restored N D s p y := by
  unfold restored
  apply (div_le_iff₀ (by positivity : (0 : ℚ) < 2048^p)).mp
  have eq : (N : ℚ) / 2^D / 2048^p = (N : ℚ) / 2^(D+11*p) := by
    rw [pow_add,pow_mul,show (2:ℚ)^11 = 2048 by norm_num]
    <;> rw [div_div]
  rw [eq]
  exact le_feeGrid ..

def coarse (q K s p y : ℕ) :=
  restored (feeNum q (fun reg => foldedXMax q K reg.high)
    (fun reg => foldedZMax q reg.high s) s p y) (84*q+11*s) s p y

def emptyRear (q K s p y : ℕ) :=
  restored (feeUnitNum q (fun reg => foldedXMax q K reg.high) s p y) (42*q) s p y

def fine (q : ℕ) (d : Fin 4) (m v : Mask) (K h s p y : ℕ) :=
  restored (feeNum q (fun reg => foldedXClass q d K m reg.high)
    (fun reg => foldedZClass q (lateClass v (limitOf q h)) v reg.high s) s p y)
    (84*q+11*s) s p y

theorem coarse_le (q K s p y : ℕ) : feeInt q K s p y ≤ coarse q K s p y := by
  unfold coarse
  refine le_trans ?_ (restored_le ..)
  exact fee_le_num q (TF := fun reg => xMax q K reg.high)
    (TR := fun reg => zMax q reg.high s)
    (TF' := fun reg => foldedXMax q K reg.high)
    (TR' := fun reg => foldedZMax q reg.high s)
    (fun reg a _ e _ => (xMax_eq q K reg.high a e).ge)
    (fun reg e _ j _ => (zMax_eq q reg.high s e j).ge) s p y

theorem empty_le (q K s p y : ℕ) : feeUnitInt q K s p y ≤ emptyRear q K s p y := by
  unfold emptyRear
  refine le_trans ?_ (restored_le ..)
  exact feeUnitInt_le_num q K (TF := fun reg => foldedXMax q K reg.high)
    (fun reg a _ e _ => (xMax_eq q K reg.high a e).ge) s p y

theorem fine_le (q : ℕ) (d : Fin 4) (m v : Mask) (K h s p y : ℕ) :
    feeFineInt q d m v K h s p y ≤ fine q d m v K h s p y := by
  unfold fine
  refine le_trans ?_ (restored_le ..)
  exact feeFineInt_le_num q d m v K h
    (TF := fun reg => foldedXClass q d K m reg.high)
    (TR := fun reg => foldedZClass q (lateClass v (limitOf q h)) v reg.high s)
    (fun reg a _ e _ => (xClass_eq q d K m reg.high a e).ge) s
    (fun reg e _ j _ => (zClass_eq q _ v reg.high s e j).ge) p y

#print axioms restored_le
#print axioms coarse_le
#print axioms empty_le
#print axioms fine_le
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
