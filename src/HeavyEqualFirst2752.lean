import HeavyEqualFrame2752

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

theorem before_first (rx : Ledger.Physical p j x) (hx : Anchor x.role t)
    (lt : t < j) (d : ℕ) (pin : placed p j.val d x.point.val)
    (date : x.role.date = j.val+d) : False := by
  have back (g : ℕ) (e : x.role.date = t.val+1+g) : placed p (t.val+1) g x.point.val := by
    have eq : j.val-(t.val+1)+d = g := by omega
    simpa only [eq] using placed_shift p j.val d x.point.val pin (t.val+1) (by omega)
  rcases hx with h|h|h|⟨i,h⟩
  · rw [h,Role.date] at date
    omega
  · rw [h,Role.date] at date
    omega
  · exact outer_apart p j x t rx h (back 0 (by rw [h,Role.date]))
  exact marker_apart p j x t rx i h (back (i.val+1) (by rw [h,Role.date]; omega))

theorem first_tie (rx : Ledger.Physical p j x) (hx : Anchor x.role t)
    (f : FrameOf) (one : f.atSite 0 (p.site (j.val+1)) 1)
    (m : ℕ) (z : ℤ) (small : m ≤ 8) (lo : 0 ≤ z) (hi : z ≤ size m)
    (pin : f.atSite m x.point (1024+z)) (day : x.role.date = j.val+1+m)
    (early : placed p j.val (m+1) x.point.val)
    (skip : x.role.root ≠ some j) : z = size m := by
  rcases lt_trichotomy t j with lt|eq|gt
  · exact False.elim (before_first p j x t rx hx lt (m+1) early (by omega))
  · subst t
    rcases hx with h|h|h|⟨i,h⟩
    · exact False.elim (skip (by rw [h,Role.root]))
    · rw [h,Role.date] at day
      omega
    · exact False.elim (skip (by rw [h,Role.root]))
    exact False.elim (skip (by rw [h,Role.root]))
  exact at_boundary f _ _ m z small lo hi pin one
    (integral _ _ _ _ (younger p j x j t rx hx gt m day))


end Tips
end MarkerTerms
#print axioms MarkerTerms.Tips.before_first
#print axioms MarkerTerms.Tips.first_tie
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
