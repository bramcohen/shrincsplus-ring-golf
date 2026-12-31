import SourceFinalCheck2752

/-! Separate retain inputs. See RetainFields2752. -/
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

theorem terminalOfWalk (walk : WalkNumerators) :
    dutyPrice (Radius.naturalDeck gridUnit) ≤ 117578906 / 10^6 :=
  source_walk (FixedUnit.receipts firstLimit walk (fun t _ => first_budget t))

theorem rowsOfDirect (direct : DirectNumerators) : CommonPairRows :=
  fun t ht => (direct t ht).trans (direct_budget t)

theorem retainFieldsOfFinal (h : finalCertificate = true) :
    CommonPairRows ∧ dutyPrice (Radius.naturalDeck gridUnit) ≤ 117578906 / 10^6 := by
  obtain ⟨direct, walk⟩ := final_sound h
  exact ⟨rowsOfDirect direct, terminalOfWalk walk⟩

theorem retainFieldsOfChecks
    (direct : ∀ t : Fin 28, 3 ≤ t.val+1 →
      zeroNat t * 2^512 ≤ directLimit t * directDen t)
    (walk : ∀ t : Fin 28, 6 ≤ t.val+1 → finalWidths t = true) :
    CommonPairRows ∧ dutyPrice (Radius.naturalDeck gridUnit) ≤ 117578906 / 10^6 := by
  apply retainFieldsOfFinal
  rw [finalCertificate, List.all_eq_true]
  intro t _
  rw [finalRow, Bool.and_eq_true]
  constructor
  · split
    next ht => exact decide_eq_true (direct t ht)
    next => rfl
  · split
    next ht => exact walk t ht
    next => rfl

#print axioms terminalOfWalk
#print axioms rowsOfDirect
#print axioms retainFieldsOfFinal
#print axioms retainFieldsOfChecks
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
