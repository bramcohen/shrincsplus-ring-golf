import SourceTriple2752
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
open RetainPacked2752.Content (scoreContent)

/-! SourceLean2752.md, Preserve separate Walk caps in one valuation. -/
def threeBase (t : Fin 28) :=
  SourceTriple2752.base (firstLimit t 0) (firstLimit t 1) (firstLimit t 2)

def protectedWeights (r : ℕ) (i : Fin 3) :=
  if i.val = 0 then r*r+1 else if i.val = 1 then r*r+r else r*r

def separateWalk (t : Fin 28) :=
  unionScore (t.val+1) sixRows (tables (t.val+1)) (protectedWeights (threeBase t))
    (setup (sourceCuts t) t)

def singleWalk (t : Fin 28) (i : Fin 3) :=
  scoreContent (setup (sourceCuts t) t i) sixRows (tables (t.val+1))

theorem separateWalk_eq (t : Fin 28) :
    separateWalk t = SourceTriple2752.pack (threeBase t)
      (singleWalk t 0) (singleWalk t 1) (singleWalk t 2) := by
  rw [separateWalk,unionScore_eq _ _ _ _ _ (fun i => rfl)]
  have a (r : ℕ) : protectedWeights r 0 = r*r+1 := rfl
  have b (r : ℕ) : protectedWeights r 1 = r*r+r := rfl
  have c (r : ℕ) : protectedWeights r 2 = r*r := rfl
  rw [a,b,c]
  unfold singleWalk SourceTriple2752.pack
  ring

def checkWidths (t : Fin 28) :=
  SourceTriple2752.check (firstLimit t 0) (firstLimit t 1) (firstLimit t 2) (separateWalk t)

theorem checkWidths_iff (t : Fin 28) :
    checkWidths t = true ↔ ∀ i : Fin 3, singleWalk t i ≤ firstLimit t i := by
  rw [checkWidths,separateWalk_eq,threeBase,SourceTriple2752.check_iff]
  constructor
  · rintro ⟨h₀,h₁,h₂⟩ i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  · exact fun h => ⟨h 0,h 1,h 2⟩

def numeratorRow (t : Fin 28) : Bool :=
  (if 3 ≤ t.val+1 then decide (packedNat t * 2^512 ≤ directLimit t * directDen t) else true) &&
  (if 6 ≤ t.val+1 then checkWidths t else true)

def numeratorCertificate := (List.finRange 28).all numeratorRow

theorem certificate_iff :
    numeratorCertificate = true ↔ PackedChecks ∧ WalkChecks := by
  rw [numeratorCertificate,List.all_eq_true]
  constructor
  · intro h
    constructor
    · intro t ht
      have row := h t (by simp)
      unfold numeratorRow at row
      rw [Bool.and_eq_true] at row
      have ok := row.1
      rw [if_pos ht] at ok
      exact of_decide_eq_true ok
    · intro t ht
      have row := h t (by simp)
      unfold numeratorRow at row
      rw [Bool.and_eq_true] at row
      have ok := row.2
      rw [if_pos ht] at ok
      exact (checkWidths_iff t).mp ok
  · rintro ⟨direct,walk⟩ t _
    unfold numeratorRow
    rw [Bool.and_eq_true]
    constructor
    · split
      next ht => exact decide_eq_true (direct t ht)
      next => rfl
    · split
      next ht => exact (checkWidths_iff t).mpr (walk t ht)
      next => rfl

theorem certificate_sound (h : numeratorCertificate = true) :
    DirectNumerators ∧ WalkNumerators := by
  obtain ⟨d,w⟩ := certificate_iff.mp h
  refine ⟨direct_checked ?_,walk_checked w⟩
  intro t ht
  rw [← pooledNat_eq,← jointNat_eq,← packedNat_eq]
  exact d t ht

theorem retain_certificate (h : numeratorCertificate = true) :
    (∑ i : Fin 26, retainedAt i) ≤ 1136 + 123/1000 :=
  retain_of_numerators (certificate_sound h).1 (certificate_sound h).2

#print axioms separateWalk_eq
#print axioms checkWidths_iff
#print axioms certificate_iff
#print axioms certificate_sound
#print axioms retain_certificate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
