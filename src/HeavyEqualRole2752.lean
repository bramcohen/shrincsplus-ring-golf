import HeavyEqualOlder2752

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
open BandSites (Role Slot)
variable (p : Path) (j : Slot) (x y : BandSites.Site) (t u : Slot)

theorem direct_apart (rx : Ledger.Physical p j x) (ry : Ledger.Physical p j y)
    (hx : x.role = .direct t) (hy : y.role = .arrival t) (point : x.point = y.point) : False := by
  have ex := rx.real
  have ey := ry.real
  unfold Sieve.Columns.Target.Realizes at ex ey
  rw [hx,point] at ex
  rw [hy] at ey
  change same y.point.val ((p.site t.val).val + 1024 + (!(p.dir t.val)).toNat : ℤ) at ex
  change same y.point.val ((p.site t.val).val + 1024 + (p.dir t.val).toNat : ℤ) at ey
  cases b : p.dir t.val <;> simp [same,b] at ex ey <;> omega

theorem same_role (rx : Ledger.Physical p j x) (ry : Ledger.Physical p j y)
    (hx : Anchor x.role t) (hy : Anchor y.role u)
    (date : x.role.date = y.role.date) (point : x.point = y.point) :
    x.role = y.role := by
  have eq := same_anchor p j x y t u rx ry hx hy date point
  subst u
  rcases hx with g|g|g|⟨i,g⟩ <;> rcases hy with h|h|h|⟨a,h⟩ <;>
    simp only [g,h,Role.date] at date <;> rw [g,h] <;> try rfl
  all_goals try omega
  · exact False.elim (direct_apart p j x y t rx ry g h point)
  · exact False.elim (direct_apart p j y x t ry rx h g point.symm)
  exact congrArg (Role.marker t) (Fin.ext (by omega))

theorem same_point (rx : Ledger.Physical p j x) (ry : Ledger.Physical p j y)
    (hx : Anchor x.role t) (hy : Anchor y.role u)
    (date : x.role.date = y.role.date) (point : x.point = y.point) :
    x = y := by
  have eq := same_role p j x y t u rx ry hx hy date point
  cases x
  cases y
  simp only [BandSites.Site.mk.injEq]
  exact ⟨eq,point⟩


end Tips
end MarkerTerms
#print axioms MarkerTerms.Tips.direct_apart
#print axioms MarkerTerms.Tips.same_role
#print axioms MarkerTerms.Tips.same_point
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
