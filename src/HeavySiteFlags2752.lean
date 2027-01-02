import HeavySiteSelect2752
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

open Donor.Ledger Uniform2752InteriorBandRates
variable (a : Bucket q) (r : Ticket) (free : Setting)

theorem low_bit {t : ℕ} (pay : t ∈ dates j free (Meeting.actual k a r))
    (after : j < t) (early : t ≤ 35) :
    (MiddleBook.flag k a r j (t/4+1)).val % 2 = 1 := by
  have h := pay
  obtain ⟨⟨z,i⟩,_,rfl⟩ := mem_image.mp h
  have miss := (mem_filter.mp ((mem j free (Meeting.actual k a r) z i).mp pay).1).2
  simp only [date,time] at after early ⊢
  rw [show (4*z.val+i.val)/4 = z.val by omega,MiddleBook.flag]
  have seen : ∃ u : Fin 4, j < 4*z.val+u.val ∧ 4*z.val+u.val ≤ 35 ∧
      centralMiss k a r (4*z.val+u.val) := ⟨i,after,early,miss⟩
  simp only [if_pos seen]
  omega

theorem shift (b : ℕ) : ∃ d : ℕ, d ≤ 1 ∧
    (MiddleBook.flag k a r j (b+1)).val = (2*(MiddleBook.flag k a r j b).val+d)%8 := by
  rw [MiddleBook.flag]
  dsimp only
  split
  · exact ⟨1,le_rfl,rfl⟩
  exact ⟨0,by decide,rfl⟩

theorem flag_on {t : ℕ} (pay : t ∈ dates j free (Meeting.actual k a r))
    (after : j < t) (early : t ≤ 35) (b : ℕ) :
    enabled b (MiddleBook.flag k a r j b).val t := by
  intro lt hi
  have low := low_bit k j a r free pay after early
  obtain ⟨x,hx,ex⟩ := shift k j a r (t/4+1)
  obtain ⟨y,hy,ey⟩ := shift k j a r (t/4+1+1)
  rcases (show b = t/4+1 ∨ b = t/4+1+1 ∨ b = t/4+1+1+1 by omega) with e|e|e
  · rw [show b-t/4-1 = 0 by omega,e]
    norm_num
    omega
  · rw [show b-t/4-1 = 1 by omega,e]
    norm_num
    omega
  rw [show b-t/4-1 = 2 by omega,e]
  norm_num
  omega
end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.low_bit
#print axioms MarkerTerms.Paid.shift
#print axioms MarkerTerms.Paid.flag_on
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
