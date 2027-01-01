import HeavyHeadBundle2752
import HeavySiteReflect2752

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
def view : View := ⟨j,!(p.dir j.val),(Ledger.target p).sibling j.val⟩

theorem alternate (a d y : ℕ) (h : placed p a d y) :
    Alternate (p.site a).val y d := by
  obtain ⟨z,hi,eq⟩ := h
  refine ⟨z,by positivity,by unfold size; exact_mod_cast hi,?_⟩
  have e : (y : ℤ) % 2049 =
      (((p.site a).val : ℤ) * 2^d + 1024 + z) % 2049 := by exact_mod_cast eq
  unfold same size
  rw [mul_comm (2^d : ℤ)]
  omega

theorem normal (h : Ledger.Physical p j y) (ng : View.guard y = false)
    (ten : (view p j).offset y = 10) : 1536 ≤ (view p j).residue y := by
  have r := Ledger.receive_of_role p j y h
  have bad : y.role ≠ .guard := by simpa only [View.guard,decide_eq_false_iff_not] using ng
  rw [Ledger.receives,if_neg bad] at r
  obtain ⟨a,d,site,eq,hi⟩ := r
  have date : y.role.date-j.val = 10 := ten
  have path := tapeReach p.site p.dir p.follows (j.val+1) (9-d)
  rw [show j.val+1+(9-d) = a by omega] at path
  rw [View.residue,ten]
  exact dest_bound ((Ledger.target p).origin j.val) (alternate p a d _ site) path (by omega)

theorem target_eight (w : Sieve.Columns.Target) (t : ℕ) :
    let z := orient (!(w.dir t)) (w.sibling t) (w.pos (t+9)).val 8 % 2049
    256 ≤ z ∧ z ≤ 511 := by
  have r := tapeReach w.pos w.dir w.follows (t+1) 8
  rw [show t+1+8 = t+9 by omega] at r
  have origin : same (orient (!(w.dir t)) (w.sibling t) (w.pos (t+1)).val 0) 1 :=
    w.origin t
  have e := transfer origin r
  obtain ⟨z,l,u,g⟩ := e
  norm_num [size,same] at u g ⊢
  omega
end Destination

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Destination.alternate
#print axioms MarkerTerms.Menus.Book.Destination.normal
#print axioms MarkerTerms.Menus.Book.Destination.target_eight
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
