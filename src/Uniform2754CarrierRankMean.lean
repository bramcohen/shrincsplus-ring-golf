import Uniform2754CarrierRankTicket
import Uniform2754CarrierRankWords

/-! A physical rank charge is bounded by the corresponding run in the
checked ticket sum. The list event implies the required set event. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
namespace Coins.Account.CarrierFinite
open Colors PhysicalRanks
variable {n : ℕ}

theorem runShares (r : Fin n → Run) :
    (∏ i, runPart (r i)) = shares (participants r) r := by
  unfold shares
  rw [← prod_subset (subset_univ (participants r)) (f := fun i => runPart (r i))
    (by intro i _ hi; simp [participants] at hi; simp [runPart,hi])]
  exact prod_congr rfl fun i hi => by
    rw [runPart,if_neg (mem_filter.mp hi).2]
    rfl

theorem meanMask (r : Fin n → Run) (m : Mask) (j : Fin 11) :
    avg (fun y => Contacts.Masks.ind (m = holesRow j r y)) =
      avg (fun v => Contacts.Masks.ind (m = holes (4*j.val) v (participants r) r)) := by
  let f := fun (b : Fin 11) (y : Paired.Row (Fin n) b) => Contacts.Masks.ind (m = holesRow b r y)
  have h := productMean f {j}
  simp only [productTest,prod_singleton] at h
  simp only [rowEq]
  change _ = avg (fun v => f j (rankRow ((readRanks n v).1) j))
  rw [averageRanks (fun R => f j (rankRow R j))]
  exact h.symm

theorem bodyPrice (Y : Colors.Body n) (j : Fin 11) :
    Y.ranks (4*j.val) ≤
      Visits.runPrice j (participants Y.run) (final Y.run).card Y.mask.toFinset Y.run := by
  have eq : 4*j.val/4 = j.val := by omega
  have lt : 4*j.val/4 < 11 := by omega
  rw [Body.ranks,runShares,Visits.runPrice]
  apply mul_le_mul_of_nonneg_right _ (sharesNN _ _)
  rw [Leg.rankMass,dif_pos lt,show (⟨4*j.val/4,lt⟩ : Fin 11) = j from Fin.ext eq,meanMask]
  unfold avg
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun v _ => ?_
  change Contacts.Masks.ind (Y.mask = holes (4*j.val) v (participants Y.run) Y.run) ≤ _
  unfold Contacts.Masks.ind
  split
  · rename_i e
    simp [Visits.atom,Visits.observed,e]
  · unfold Visits.atom
    split <;> norm_num

#print axioms bodyPrice
end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
