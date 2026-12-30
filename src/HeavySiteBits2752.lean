import HeavySiteFlags2752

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

open Donor.Ledger Uniform2752InteriorBandRates

theorem all_on (s t : ℕ) : keep j s 7 t := by
  right
  intro lt hi
  have h : s/4-t/4-1 ≤ 2 := by omega
  generalize s/4-t/4-1 = n at h ⊢
  interval_cases n <;> decide

theorem pair_on {b t f : ℕ} (h : enabled b f t) :
    enabled b (2*(f/2)+1) t := by
  intro lt hi
  have g := h lt hi
  have e : b-t/4-1 ≤ 2 := by omega
  generalize b-t/4-1 = n at e g ⊢
  interval_cases n <;> norm_num at g ⊢ <;> omega

theorem four_on {b t f : ℕ} (h : enabled b f t) :
    enabled b (4*(f/4)+3) t := by
  intro lt hi
  have g := h lt hi
  have e : b-t/4-1 ≤ 2 := by omega
  generalize b-t/4-1 = n at e g ⊢
  interval_cases n <;> norm_num at g ⊢ <;> omega

variable (a : Bucket q) (r : Ticket) (free : Setting)

theorem keep_paid {t : ℕ} (pay : t ∈ dates j free (Meeting.actual k a r))
    (early : t ≤ 35) (s : ℕ) :
    keep j s (MiddleBook.flag k a r j (s/4)).val t := by
  rcases le_or_gt t j with le|gt
  · exact .inl le
  exact .inr (flag_on k j a r free pay gt early _)

theorem arrival_keep {t : ℕ} (pay : t ∈ dates j free (Meeting.actual k a r))
    {s : ℕ} (hs : s < 44) (lo : 10 ≤ s-t) :
    keep j s (2*((MiddleBook.flag k a r j (s/4)).val/2)+1) t := by
  exact Or.imp id pair_on (keep_paid k j a r free pay (by omega) s)

theorem guard_keep {t : ℕ} (pay : t ∈ dates j free (Meeting.actual k a r))
    (lo : 9 ≤ 44-t) :
    keep j 44 (4*((MiddleBook.flag k a r j 11).val/4)+3) t := by
  exact Or.imp id four_on (keep_paid k j a r free pay (by omega) 44)
end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.all_on
#print axioms MarkerTerms.Paid.pair_on
#print axioms MarkerTerms.Paid.four_on
#print axioms MarkerTerms.Paid.keep_paid
#print axioms MarkerTerms.Paid.arrival_keep
#print axioms MarkerTerms.Paid.guard_keep
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
