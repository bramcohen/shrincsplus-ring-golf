import HeavyPaidRealize2752
import HeavyRootPass2752
import Uniform2752InteriorBandPhysicalPoly
import Uniform2752InteriorBandLatePhysical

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

variable (a : Bucket q) (r : Ticket) (free : Setting)

def prior :=
  ∀ i < j, Direct (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) i ∨
    Immediate (Event.tapes k a) (Event.path k r) i

theorem unresolved {t : ℕ} (pay : t ∈ dates j free (Meeting.actual k a r)) :
    Cover.Unres (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) t := by
  have mis : centralMiss k a r t := by
    have h := pay
    obtain ⟨⟨z,i⟩,_,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp ((mem j free (Meeting.actual k a r) z i).mp pay).1).2
  rintro ⟨l,eq,alt⟩
  have same := mis l eq
  exact alt.elim (fun h => h same.1) (fun h => (not_le.mpr same.2) h)

namespace Witness
open Donor.Codes
variable {X C : Type} [Fintype X] [DecidableEq X] (s : Scheme X C) (m : Menu s) (P : C → Prop)

def PaidOne := ∃ c ∈ m.picks, P c ∧ 1 ≤ s.wt c

theorem score_one (h : PaidOne s m P) : 1 ≤ score s P m := by
  obtain ⟨c,mem,pass,le⟩ := h
  exact le.trans (single_le_sum (f := s.wt) (fun x _ => s.nn x)
    (mem_filter.mpr ⟨mem,pass⟩))

theorem score_many {Y : Type} (T : Finset Y) (w : Y → ℚ) (g : Y → C)
    (inj : Set.InjOn g T) (map : ∀ u ∈ T, g u ∈ m.picks ∧ P (g u) ∧ w u ≤ s.wt (g u))
    (paid : 1 ≤ ∑ u ∈ T, w u) : 1 ≤ score s P m := by
  have sub : T.image g ⊆ m.picks.filter P := by
    intro x hx
    obtain ⟨u,h,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨(map u h).1,(map u h).2.1⟩
  refine paid.trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => s.nn x)))
  rw [sum_image inj]
  exact sum_le_sum fun u h => (map u h).2.2

end Witness
end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.unresolved
#print axioms MarkerTerms.Paid.Witness.score_one
#print axioms MarkerTerms.Paid.Witness.score_many
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
