import HeavyEqualGuard2752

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

open GuardPower.Exchange PhysicalRanks Target.Owners Donor
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Tips
open BandSites (Slot Role)
variable (k : Fin 3) (r : Ticket) (j : Slot) (y : BandSites.Site)

theorem sibling_eq :
    ((firstFrame k r j.val).site.val : ℤ) = (Ledger.target (Event.path k r)).sibling j.val := by
  change (((2*((Event.path k r).site j.val).val + (!(Event.path k r).dir j.val).toNat)
    % 2049 : ℕ) : ℤ) =
    child ((Event.path k r).site j.val).val (!(Event.path k r).dir j.val).toNat
  unfold child
  omega

def Front44 := ∀ i, y.role = .first j i → i.val = 8 →
    ∃ z : ℤ, 0 < z ∧ z < size i.val ∧
      (firstFrame k r j.val).atSite i.val y.point (1024+z)

theorem safe44 (early : j.val < 36) (physical : Ledger.Physical (Event.path k r) j y)
    (keep : Interior44 (Event.path k r) y) (front : Front44 k r j y)
    (date : y.role.date = 44) (ng : y.role ≠ .guard) :
    At safe ((Event.path k r).site 44) y.point := by
  have h := physical.real
  have day := date
  unfold Sieve.Columns.Target.Realizes at h
  cases role : y.role <;> rw [role,Role.date] at date <;> try omega
  · rename_i t
    rw [role] at h
    exact outer44 _ _ _ date h
  · rename_i t i
    rw [role] at h
    obtain ⟨a,l,g,e⟩ := h
    have tip : Tip (Event.path k r) t.val i a y.point := ⟨l,g,e⟩
    exact marker44 _ _ _ _ _ tip date (keep day t i role a tip)
  · rename_i t i
    rw [role] at h
    change t = j at h
    subst t
    obtain ⟨z,lo,hi,pin⟩ := front i role (by omega)
    unfold FrameOf.atSite at pin
    rw [sibling_eq k r j] at pin
    exact first44 _ _ _ _ z early (by omega) date ⟨lo,hi⟩ pin
  exact False.elim (ng role)


end Tips
end MarkerTerms
#print axioms MarkerTerms.Tips.sibling_eq
#print axioms MarkerTerms.Tips.safe44
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
