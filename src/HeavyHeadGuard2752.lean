import HeavyHeadNormal2752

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

namespace Menus
open Donor Donor.Codes BandSites
variable {X : Type} [Fintype X] [DecidableEq X]
namespace Book
open Contacts.RootElim
variable (B : Book X)

open Contacts.Sieve Contacts.Sieve.Large.Direct.Late
variable (f : View) {x : X → Arc} {a : X → ℚ} {E : Finset X}

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Contacts.Sieve.Columns

namespace Destination
variable (p : Path) (j : BandSites.Slot) (y : BandSites.Site)
theorem reflect_far (rev : Bool) (s x y z : ℤ)
    (l : 512 ≤ z) (u : z ≤ 1537) (eq : same y (x+z))
    (lo : 256 ≤ orient rev s x 8 % 2049) (hi : orient rev s x 8 % 2049 ≤ 511) :
    ∃ t j : ℤ, 256 ≤ t ∧ t ≤ 511 ∧ 512 ≤ j ∧ j ≤ 1537 ∧
      orient rev s y 8 % 2049 = t+j := by
  refine ⟨orient rev s x 8 % 2049,if rev then 2049-z else z,lo,hi,?_⟩
  cases rev <;> norm_num [orient,same,size] at * <;> omega

theorem guard_nine (h : Ledger.Physical p j y) (g : View.guard y = true)
    (nine : (view p j).offset y = 9) :
    ∃ t z : ℤ, 256 ≤ t ∧ t ≤ 511 ∧ 512 ≤ z ∧ z ≤ 1537 ∧ (view p j).residue y = t+z := by
  have role : y.role = .guard := of_decide_eq_true g
  obtain ⟨z,l,u,e⟩ := Ledger.ready_guard p y (Ledger.receive_of_role p j y h) role
  have date : y.role.date-j.val = 9 := nine
  rw [show y.role.date = j.val+9 by omega] at e
  obtain ⟨lo,hi⟩ := target_eight (Ledger.target p) j.val
  rw [View.residue,nine]
  exact reflect_far _ _ _ _ z l u e lo hi

theorem allowed (h : Ledger.Physical p j y) : (view p j).Allowed y :=
  ⟨normal p j y h,guard_nine p j y h⟩

def physicalEdge (u v : BandSites.Site) :=
  if u.role.root = none then (0:ℚ) else (Ledger.connection u v).delta

theorem cap (u : BandSites.Site) (src : Ledger.Physical p j u) (dst : Ledger.Physical p j y) :
    physicalEdge u y * 2048 ≤ excess u y := by
  cases own : u.role.root with
  | none => simpa [physicalEdge,own] using excess_nonneg u y
  | some t =>
    simpa [physicalEdge,own] using Ledger.edge_bound p t u y own
      (Ledger.send_of_role p j u src t own) (Ledger.receive_of_role p j y dst)
end Destination

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Destination.reflect_far
#print axioms MarkerTerms.Menus.Book.Destination.guard_nine
#print axioms MarkerTerms.Menus.Book.Destination.allowed
#print axioms MarkerTerms.Menus.Book.Destination.cap
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
