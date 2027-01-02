import HeavyEqualAnchor2752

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

theorem marker_apart (real : Ledger.Physical p j x) (i : Fin 8) (hx : x.role = .marker t i)
    (later : placed p (t.val+1) (i.val+1) x.point.val) : False := by
  have e := real.real
  unfold Sieve.Columns.Target.Realizes at e
  rw [hx] at e
  obtain ⟨z,l,h,g⟩ := e
  obtain ⟨a,lo,hi,s⟩ := child_interval p t.val (i.val+1) x.point later
  rw [size_succ] at hi s
  apply split_quarters (p.dir t.val) (size i.val) z a (p.site t.val).val
    (size_pos _) (upper i) l h lo hi
  unfold same at g s ⊢
  exact g.symm.trans s

theorem no_older (rx : Ledger.Physical p j x) (ry : Ledger.Physical p j y)
    (hx : Anchor x.role t) (hy : Anchor y.role u) (lt : t < u)
    (date : x.role.date = y.role.date) (point : x.point = y.point) : False := by
  have atChild (d : ℕ) (e : x.role.date = t.val+1+d) :
      placed p (t.val+1) d x.point.val := by
    rw [point]
    exact younger p j y t u ry hy lt d (date.symm.trans e)
  obtain ⟨r,_,day⟩ := anchored p j y u ry hy
  rcases hx with h|h|h|⟨i,h⟩
  · rw [h,Role.date] at date
    omega
  · rw [h,Role.date] at date
    omega
  · exact outer_apart p j x t rx h (atChild 0 (by rw [h,Role.date]))
  exact marker_apart p j x t rx i h (atChild (i.val+1) (by rw [h,Role.date]; omega))

theorem same_anchor (rx : Ledger.Physical p j x) (ry : Ledger.Physical p j y)
    (hx : Anchor x.role t) (hy : Anchor y.role u)
    (date : x.role.date = y.role.date) (point : x.point = y.point) : t = u := by
  rcases lt_trichotomy t u with lt|eq|gt
  · exact False.elim (no_older p j x y t u rx ry hx hy lt date point)
  · exact eq
  exact False.elim (no_older p j y x u t ry rx hy hx gt date.symm point.symm)


end Tips
end MarkerTerms
#print axioms MarkerTerms.Tips.marker_apart
#print axioms MarkerTerms.Tips.no_older
#print axioms MarkerTerms.Tips.same_anchor
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
