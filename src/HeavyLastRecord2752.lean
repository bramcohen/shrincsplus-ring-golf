import HeavyLastFirst2752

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
def Retains (p : Path) (y : BandSites.Site) :=
  y.role.date = 45 → ∀ t : BandSites.Slot, ∀ i, y.role = .marker t i → ∀ x, Tip p t.val i x y.point →
    size i.val = 1 → x = (!(p.dir t.val)).toNat

theorem retained45 (p : Path) (j : BandSites.Slot) (y : BandSites.Site)
    (early : j.val < 36) (physical : Ledger.Physical p j y)
    (keep : Retains p y) (date : y.role.date = 45) :
    EndTip (p.site 44) y.point := by
  have h := physical.real
  unfold Sieve.Columns.Target.Realizes at h
  cases role : y.role <;> rw [role,BandSites.Role.date] at date <;> try omega
  · rename_i t i
    rw [role] at h
    obtain ⟨x,l,u,e⟩ := h
    have tip : Tip p t.val i x y.point := ⟨l,u,e⟩
    exact marker45 p _ _ x _ tip date (keep (by rw [role,BandSites.Role.date]; exact date) t i role x tip)
  rename_i t i
  rw [role] at h
  change t = j at h
  subst t
  omega

variable {q : ℕ} {k : Fin 3} {j : BandSites.Slot} {s : Source q} {l : Timeline} {N : Fin 5}
  {d : Fin N.val → ↥shifts} {x : Core k} {f : Setting} {v : Data} {u : Index k l N q}
  {h : Reference q k j.val l f} {p : Orders l f} {y : History l f} {t : Trials (Fin q)}

theorem record (row : Paid.Realized k j.val s l N d x f v u h p y t)
    (z : BandSites.Site) (early : j.val < 36)
    (physical : Ledger.Physical (Event.path k (unpack q t).2) j z)
    (keep : Retains (Event.path k (unpack q t).2) z) (i : Fin q)
    (atPoint : (Event.path k ((unpack q t).1 i)).site z.role.date = z.point) :
    (Target.Owners.path k (u.1 i)).site z.role.date = z.point := by
  obtain ⟨w,hw⟩ := row.residual
  refine (same_site k u.2.1 d t x u.1 w hw i z.role.date z.limit ?_).trans atPoint
  intro date
  rw [date] at atPoint
  change EndTip ((Event.path k (unpack q t).2).site 44)
    ((Event.path k ((unpack q t).1 i)).site 45)
  rw [atPoint]
  exact retained45 _ j z early physical keep date

end Tips
end MarkerTerms
#print axioms MarkerTerms.Tips.retained45
#print axioms MarkerTerms.Tips.record
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
