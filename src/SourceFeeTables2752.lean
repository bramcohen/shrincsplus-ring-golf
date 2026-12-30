import SourceTicketFold2752
import Uniform2752RetainFeeGrid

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

#print axioms frontTable_eq
#print axioms rearTable_eq
#print axioms xMax_eq
#print axioms zMax_eq
#print axioms xClass_eq
#print axioms zClass_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
