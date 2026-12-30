import SourceLoadProjection2752
import SourceFinalCheck2752

/-! SourceLoadProjection2752.md. -/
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
open RetainBatch2752 (Batch value adaptive)
open Retain2752.FoldFees (zeroCost zeroCost_eq zeroFront zeroFront_eq)

open RetainBatch2752 (adaptive_eq append_eq expand_eq scale_eq)
open Retain2752.FoldFees (projection three_project stateCode sliceThree
  sliceMove sliceMove_eq fastMove_eq wordColumns)

def selectLoad (q : ℕ) : Batch Marked → Batch Marked
  | [] => []
  | (s,w)::xs =>
    if s.base.size ≤ q then
      (s, w * projection q s.base.size) :: selectLoad q xs
    else selectLoad q xs

theorem selectLoad_value (q : ℕ) (F : Marked → ℕ) (xs : Batch Marked) :
    value F (selectLoad q xs) = value (fun s => projection q s.base.size * F s) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨s,w⟩
    by_cases h : s.base.size ≤ q
    · simp only [selectLoad, if_pos h, value, ih, Nat.mul_assoc]
    · have z : projection q s.base.size = 0 := by
        rw [projection, Nat.descFactorial_of_lt (by omega : q < s.base.size), Nat.zero_mul]
      simp only [selectLoad, if_neg h, value, ih, z, Nat.zero_mul, Nat.mul_zero, Nat.zero_add]

def loadScale (t : Fin 28) :=
  Nat.factorial 28 * (15*31*63)^(3*(28-(t.val+1)))

def projectedPart (t : Fin 28) (k i j : Fin 3) (u : ℕ) :=
  RetainBatch2752.scale (poolWeight t k i j * u^(3*(28-(t.val+1))))
    (selectLoad (t.val+1) (sliceThree k 28))

theorem projectedPart_value (t : Fin 28) (k i j : Fin 3) (u : ℕ)
    (hu : u * (Event.width k - 1) = 15*31*63) (F : Marked → ℕ) :
    value F (projectedPart t k i j u) =
      loadScale t * value F (RetainBatch2752.scale (poolWeight t k i j)
        (sliceThree k (t.val+1))) := by
  have hq : t.val+1 ≤ 28 := t.isLt
  rw [projectedPart,scale_eq,selectLoad_value,three_project k _ hq,scale_eq,loadScale,
    ← hu,mul_pow]
  ac_rfl

def projectedStart (t : Fin 28) :=
  adaptive stateCode 23 (projectedPart t 0 1 2 (31*63) ++
    projectedPart t 1 0 2 (15*63) ++ projectedPart t 2 0 1 (15*31))

theorem projectedStart_value (t : Fin 28) (F : Marked → ℕ) :
    value F (projectedStart t) = loadScale t * value F (sliceStart t) := by
  simp only [projectedStart,sliceStart,adaptive_eq,append_eq,Nat.mul_add,
    projectedPart_value t 0 1 2 (31*63) (by decide) F,
    projectedPart_value t 1 0 2 (15*63) (by decide) F,
    projectedPart_value t 2 0 1 (15*31) (by decide) F]

def projectedZeroNat (t : Fin 28) :=
  let q := t.val+1
  let xs := sliceMove 0 q 4 (projectedStart t)
  ∑ d : Fin 4, ∑ z ∈ Seam.PhysicalSum.Bands.first d,
    value (zeroCost q d z) (zeroFront (Event.width 0) q z xs)

theorem projectedZeroNat_eq (t : Fin 28) :
    projectedZeroNat t = loadScale t * zeroNat t := by
  simp only [projectedZeroNat,zeroNat,sliceEnd,zeroFront,wordColumns,
    adaptive_eq,expand_eq,sliceMove_eq,fastMove_eq,projectedStart_value,Finset.mul_sum]

theorem projected_direct (t : Fin 28) :
    projectedZeroNat t * 2^512 ≤ loadScale t * (directLimit t * directDen t) ↔
      zeroNat t * 2^512 ≤ directLimit t * directDen t := by
  rw [projectedZeroNat_eq, Nat.mul_assoc]
  have pos : 0 < loadScale t :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (by decide : 0 < 15*31*63))
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h pos,Nat.mul_le_mul_left _⟩

def projectedRow (t : Fin 28) : Bool :=
  (if 3 ≤ t.val+1 then decide
    (projectedZeroNat t * 2^512 ≤ loadScale t * (directLimit t * directDen t)) else true) &&
  (if 6 ≤ t.val+1 then finalWidths t else true)

def projectedCertificate := (List.finRange 28).all projectedRow

theorem projected_eq : projectedCertificate = finalCertificate := by
  have h : projectedRow = finalRow := by
    funext t
    by_cases c : zeroNat t * 2^512 ≤ directLimit t * directDen t
    · simp [projectedRow,finalRow,c,(projected_direct t).mpr c]
    · have d := mt (projected_direct t).mp c
      simp [projectedRow,finalRow,c,d]
  rw [projectedCertificate,h,finalCertificate]

theorem projected_sound (h : projectedCertificate = true) : DirectNumerators ∧ WalkNumerators :=
  final_sound (projected_eq.symm.trans h)

#print axioms selectLoad
#print axioms selectLoad_value
#print axioms loadScale
#print axioms projectedPart
#print axioms projectedPart_value
#print axioms projectedStart
#print axioms projectedStart_value
#print axioms projectedZeroNat
#print axioms projectedZeroNat_eq
#print axioms projected_direct
#print axioms projectedRow
#print axioms projectedCertificate
#print axioms projected_eq
#print axioms projected_sound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
