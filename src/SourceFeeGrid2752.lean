import SourceTicketFold2752
import Uniform2752RetainFeeGrid
import Uniform2752RetainPairPrices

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

namespace FoldFees

set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

def frontTable (q : ℕ) (d : Fin 4) (count : ℕ) (m : Mask) (big : Bool) :=
  let z := Ordinary2754.cap q
  let h := count*(2^(d.val+1)-2)
  TicketProduct.first q big d m false (Ordinary2754.Second.need q z (28+d.val+1) 512 - h) +
  TicketProduct.first q big d m true (256-Wave.window q z (36-(28+d.val+1)) 256-q*2-h)

theorem frontTable_eq (q : ℕ) (d : Fin 4) (K : ℕ) (m : Mask) (big : Bool) :
    frontTable q d K m big = initialRows q d K m big := by
  simp only [frontTable,initialRows,TicketProduct.first_eq]

def rearTable (q h : ℕ) (m : Mask) (big : Bool) := TicketProduct.last q big h m

theorem rearTable_eq (q h : ℕ) (m : Mask) (big : Bool) :
    rearTable q h m big = finalRows q h m big := TicketProduct.last_eq ..

def foldedXMax (q K : ℕ) (big : Bool) (l j : ℕ) : ℕ :=
  ((univ : Finset (Fin 4 × Mask)).filter fun x => x.2 ∈ first x.1).sup
    fun x => frontTable q x.1 K x.2 big l 0 j

theorem xMax_eq (q K : ℕ) (big : Bool) (l j : ℕ) :
    foldedXMax q K big l j = xMax q K big l j := by
  simp only [foldedXMax,xMax,frontTable_eq]

def foldedZMax (q : ℕ) (big : Bool) (s e j : ℕ) : ℕ :=
  max (((univ : Finset (Fin 12 × Mask)).filter fun x => MenuDP.allowed q (x.1.val, x.2) ∧ x.2 ≠ ∅ ∧
        (x.1.val ≤ 5 ∨ 10 ≤ x.1.val)).sup
        fun x => rearTable q x.1.val x.2 big e s j)
    (((univ.erase (∅ : Mask)) ×ˢ range (q+1)).sup
        fun x => rearTable q (lateClass x.1 (limitOf q x.2)) x.1 big e s j)

theorem zMax_eq (q : ℕ) (big : Bool) (s e j : ℕ) :
    foldedZMax q big s e j = zMax q big s e j := by
  simp only [foldedZMax,zMax,rearTable_eq]

def foldedXClass (q : ℕ) (d : Fin 4) (K : ℕ) (m : Mask) (big : Bool) (l j : ℕ) : ℕ :=
  if 13 ≤ q ∧ big then
    ((univ : Finset (Fin 4 × Mask)).filter fun x => x.2 ∈ first x.1 ∧ x.2.card = m.card).sup
      fun x => frontTable q x.1 K x.2 big l 0 j
  else frontTable q d K m big l 0 j

theorem xClass_eq (q : ℕ) (d : Fin 4) (K : ℕ) (m : Mask) (big : Bool) (l j : ℕ) :
    foldedXClass q d K m big l j = xClass q d K m big l j := by
  simp only [foldedXClass,xClass,frontTable_eq]

def foldedZClass (q n : ℕ) (v : Mask) (big : Bool) (s e j : ℕ) : ℕ :=
  if 13 ≤ q ∧ (big ∨ 4 ≤ s) then
    ((univ : Finset (Fin 12 × Mask)).filter fun x =>
        MenuDP.allowed q (x.1.val, x.2) ∧ lastKey (x.1.val, x.2) = lastKey (n % 12, v)).sup
      fun x => rearTable q x.1.val x.2 big e s j
  else rearTable q n v big e s j

theorem zClass_eq (q n : ℕ) (v : Mask) (big : Bool) (s e j : ℕ) :
    foldedZClass q n v big s e j = zClass q n v big s e j := by
  simp only [foldedZClass,zClass,rearTable_eq]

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

end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
