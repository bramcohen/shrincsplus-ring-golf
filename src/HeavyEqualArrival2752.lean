import HeavyEqualBoundary2752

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
open Target
variable (k : Fin 3) (r : Ticket) (hj : j.val < 36)

theorem arrival_role (rx : Ledger.Physical (Event.path k r) j x) (hx : Anchor x.role t)
    (m : ℕ) (hm : m < 6) (hu : u.val = j.val+1+m)
    (zero : NearArc.zeroPrefix k r j.val hj (m+1))
    (day : x.role.date = j.val+1+m)
    (pin : (firstFrame k r j.val).atSite m x.point (1024+size m)) :
    x.role = .arrival u := by
  have prev : NearArc.zeroPrefix k r j.val hj m := by
    unfold NearArc.zeroPrefix at zero ⊢
    rw [zeros,Bool.and_eq_true] at zero
    exact zero.1
  have on := NearArc.at_size k r j.val hj hm.le prev
  have bit := (NearArc.zero_bit k r j.val hj hm zero).symm
  rw [← hu] at on bit
  exact at_turn _ j x t u rx hx (day.trans hu.symm) _ m on pin false bit

theorem boundary_only (rx : Ledger.Physical (Event.path k r) j x) (hx : Anchor x.role t)
    (ry : Ledger.Physical (Event.path k r) j y) (m : Fin 9)
    (hy : y.role = .first j m) (skip : x.role.root ≠ some j)
    (z : ℤ) (lo : 0 ≤ z) (hi : z ≤ size m.val)
    (pin : (firstFrame k r j.val).atSite m.val y.point (1024+z))
    (day : x.role.date = y.role.date) (point : x.point = y.point) : z = size m.val := by
  have h := ry.first j m hy
  rw [← point] at h pin
  rw [hy,Role.date] at day
  exact first_tie _ j x t rx hx _ (NearArc.base k r j.val) _ z (by omega) lo hi pin day h skip


end Tips
end MarkerTerms
#print axioms MarkerTerms.Tips.arrival_role
#print axioms MarkerTerms.Tips.boundary_only
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
