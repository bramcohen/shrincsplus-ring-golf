import HeavyPaidDates2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

namespace Paid
open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (k : Fin 3) (j : ℕ)

variable (a : Setting) (A : Bucket q) (r : Ticket) (v : Data)

def unitRate (t : ℕ) : ℚ := (v.miss t : ℚ) / 2^88

theorem paid_iff (z : Fin 11) (i : Fin 4) :
    time z i ∈ dates j a (Meeting.actual k A r) ↔
      centralMiss k A r (time z i) ∧ a z ≠ some i ∧ time z i ≠ j := by
  rw [mem]
  simp only [Meeting.actual,mem_filter,mem_univ,true_and,time]

theorem product :
    (∏ t ∈ dates j a (Meeting.actual k A r), unitRate v t) = productAt k j a v A r := by
  rw [dates,prod_image date_inj.injOn,Finset.prod_sigma,productAt]
  refine prod_congr rfl fun z _ => ?_
  rw [localSet,prod_filter]
  refine prod_congr rfl fun i _ => ?_
  by_cases e : time z i = j <;> simp [unitRate,date,e]

variable (M : Fin 11 → Words.Mask)

def before := (dates j a M).filter fun t => t < j
def afterSet := (dates j a M).filter fun t => j < t

theorem partition :
    (∏ t ∈ before j a M, unitRate v t) * (∏ t ∈ afterSet j a M, unitRate v t) =
      ∏ t ∈ dates j a M, unitRate v t := by
  have dis : Disjoint (before j a M) (afterSet j a M) := by
    exact disjoint_left.mpr fun t h g => (mem_filter.mp h).2.asymm (mem_filter.mp g).2
  have eq : before j a M ∪ afterSet j a M = dates j a M := by
    ext t
    rw [before,afterSet,mem_union,mem_filter,mem_filter]
    exact ⟨fun h => h.elim And.left And.left,fun h =>
      ((valid j a M h).2.lt_or_gt).imp (fun e => ⟨h,e⟩) (fun e => ⟨h,e⟩)⟩
  rw [← prod_union dis,eq]
end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.paid_iff
#print axioms MarkerTerms.Paid.product
#print axioms MarkerTerms.Paid.partition
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
