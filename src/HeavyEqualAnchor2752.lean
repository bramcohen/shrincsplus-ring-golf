import HeavyEqualShift2752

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

def Anchor (r : Role) (a : Slot) :=
  r = .direct a ∨ r = .arrival a ∨ r = .outer a ∨ ∃ i, r = .marker a i

theorem anchored (real : Ledger.Physical p j x) (own : Anchor x.role t) :
    ∃ d, placed p t.val d x.point.val ∧ x.role.date = t.val+d := by
  by_cases a : x.role = .arrival t
  · have g := real.real
    unfold Sieve.Columns.Target.Realizes at g
    rw [a] at g
    exact ⟨0,Ledger.alternate_placed p _ _ _ (Sieve.Columns.at_root _ g),by rw [a,Role.date]⟩
  have root : x.role.root = some t := by
    rcases own with h|h|h|⟨i,h⟩
    · rw [h,Role.root]
    · contradiction
    · rw [h,Role.root]
    rw [h,Role.root]
  exact Ledger.send_of_role p j x real t root

theorem younger (real : Ledger.Physical p j y) (own : Anchor y.role u)
    (lt : t < u) (d : ℕ) (day : y.role.date = t.val+1+d) :
    placed p (t.val+1) d y.point.val := by
  obtain ⟨g,hg,e⟩ := anchored p j y u real own
  have e' : u.val-(t.val+1)+g = d := by omega
  simpa only [e'] using placed_shift p u.val g y.point.val hg (t.val+1) (by omega)

theorem outer_apart (real : Ledger.Physical p j x) (hx : x.role = .outer t)
    (later : placed p (t.val+1) 0 x.point.val) : False := by
  have e := real.real
  unfold Sieve.Columns.Target.Realizes at e
  rw [hx] at e
  change same x.point.val ((p.site (t.val+1)).val + 1024 +
    (if p.dir t.val then -1 else 2) : ℤ) at e
  obtain ⟨z,l,h,g⟩ := integral p (t.val+1) 0 x.point later
  norm_num [size] at h g
  unfold same at e g
  split at e <;> omega


end Tips
end MarkerTerms
#print axioms MarkerTerms.Tips.anchored
#print axioms MarkerTerms.Tips.younger
#print axioms MarkerTerms.Tips.outer_apart
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
