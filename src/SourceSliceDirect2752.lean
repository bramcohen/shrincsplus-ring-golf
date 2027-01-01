import SourceSlicePrice2752
import SourceWordCertificate2752

/-! SourceLean2752.md, Exact dyadic terminal path. -/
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
open RetainBatch2752 (Batch value append_eq expand expand_eq radix_eq)

open RetainBatch2752 (adaptive adaptive_eq)

def sliceTick (P : Shelf) (u : ℕ) (b : Fin 11) (m : Mask) (k n t j : ℕ) (z : Bool) :=
  if z ∧ j=k+n then 0 else
    sliceSplit (P u b 0) (P u b 2) (decide (t=0)) b.val (2^500) (k+n) (n-t) t j (maskSlot m) z

def sliceLast (E : Catalogue) (v : Mask) (k n t j : ℕ) :=
  sliceFinal E 8 (2^500) (k+n) (n-t) t j (maskSlot v)

def slicePair (P : Shelf) (k : Fin 3) (b : Fin 11) (s : Marked) (n t c : ℕ) :=
  if n < 26 then
    branch (fun _ => 1) (fun j =>
      deposit (s.step j n t c 0) (sliceTick P (Event.width k) b ∅ s.base.lit n t j false) ++
      deposit (s.step j n t c 1) (sliceTick P (Event.width k) b ∅ s.base.lit n t j true))
      (s.base.lit+n+1)
  else []

def sliceScatter (P : Shelf) (k : Fin 3) (q : ℕ) (b : Fin 11) (s : Marked) :=
  let A := s.three
  let B := s.base.three - s.three
  let n := q-s.base.size
  let r := ratio k b
  let M := prefixDigit A B n q r.1 r.2
  dualBatch s.base.two s.two fun i p =>
    branch M (fun t => slicePair P k b s (i+t) i p) (A+B+n+1)

def sliceThree (k : Fin 3) (q : ℕ) : Batch Marked :=
  let f := fun p xs => adaptive stateCode 23 (expand (sliceScatter shelf k q (stage p)) xs)
  f 4 (f 5 (f 6 (fastSeeds k q)))

def sliceMove (k : Fin 3) (q : ℕ) : ℕ → Batch Marked → Batch Marked
  | 0, xs => xs
  | p+1, xs =>
    sliceMove k q p (adaptive stateCode 23 (expand (sliceScatter shelf k q (stage p)) xs))

theorem slicePair_eq : slicePair = scatterPair := by
  funext P k b s n t c
  simp only [slicePair, scatterPair, sliceTick, aTick, sliceSplit_eq]

theorem sliceScatter_eq : sliceScatter = fusedScatter := by
  funext P k q b s
  simp only [sliceScatter, fusedScatter, slicePair_eq]

theorem sliceThree_eq : sliceThree = fastThree := by
  funext k q
  simp only [sliceThree, fastThree, sliceScatter_eq]

theorem sliceMove_eq (k : Fin 3) (q n : ℕ) (xs : Batch Marked) :
    sliceMove k q n xs = fastMove k q n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => rw [sliceMove, fastMove, sliceScatter_eq, ih]

def slicePeak (P : Shelf) (u : ℕ) (m : Mask) (k n j : ℕ) :=
  peakNat (fun t => sliceTick P u 7 m k n t j false + sliceTick P u 7 m k n t j true) n

def sliceRear (E : Catalogue) (v : Mask) (j b c : ℕ) :=
  peakNat (fun t => sliceLast E v j b t c) b

variable (P : Shelf) (E : Catalogue) (u q : ℕ) (d : Fin 4) (m : Mask)

def sliceBatch (x : FourCounts) : Batch FourCounts :=
  let (k,n,L,l) := x
  if n < 26 then tabulateB (fun j =>
    emitB (k+n,j,L,l) (slicePeak P u m k n j)) (k+n+1)
  else []

def sliceCost (x : FourCounts) : ℕ :=
  let (K,j,L,l) := x
  ∑ b ∈ range (L+1), fastChoose L b *
    if b < 26 then
      foldRear q d m K j b (L-b) l (fun c v => sliceRear E v j b c) *
        2^(278-cellShift q (K-j) (L-b))
    else 0

def sliceFront (xs : Batch Marked) :=
  adaptive (countIndex 32) 20 (expand (sliceBatch P u m) (wordColumns q xs))

theorem sliceBatch_eq : sliceBatch P u m = frontBatch P u m := by
  funext x
  rcases x with ⟨k,n,L,l⟩
  simp only [sliceBatch, frontBatch, slicePeak, frontPeak, sliceTick, aTick, sliceSplit_eq]

theorem sliceCost_eq : sliceCost E q d m = quickCost E q d m := by
  funext x
  rcases x with ⟨K,j,L,l⟩
  simp only [sliceCost, quickCost, sliceRear, rearPeak, sliceLast, dTick, sliceFinal_eq]

theorem sliceFront_eq : sliceFront P u q m = wordFront q m P u := by
  funext xs
  simp only [sliceFront, wordFront, sliceBatch_eq]

#print axioms slicePair_eq
#print axioms sliceScatter_eq
#print axioms sliceThree_eq
#print axioms sliceMove_eq
#print axioms sliceBatch_eq
#print axioms sliceCost_eq
#print axioms sliceFront_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
