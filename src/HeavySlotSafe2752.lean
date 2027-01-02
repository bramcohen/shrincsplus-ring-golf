import HeavySlotRoots2752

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
open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (W : Book X) (k : Fin 3) (l : Timeline) (N : Fin 5) (x : Core k)
  (f free : Setting) (B : Finset (Index k l N q))
  (h : ↥B → Reference q k W.layout.first.val l f) (T : Finset (↥B × Orders l f))
  (S : Finset (Fin q)) (v : Data) (y : History l f)
  (s : Source q) (d : Fin N.val → ↥shifts) (t : ↥T → Trials (Fin q))

variable (b : X → ℚ) (R : Finset X) (near : Bool)

open Paid.Recovery
open Paid.Carry
open Visits
variable (A : Finset X) {m : ℕ} (J : Finset ↥T) (names : ↥T → Fin m → Fin q)
  (u : Log.Budget W.allowedEdge b W.edge R A (J.image names))
  (tested : (Fin m → Fin q) → Fin q → Bool)
  (release : ↥T → Fin m → ℕ) (start : ↥T → Fin q → ℕ)
namespace Run
variable (data : Rows k W.layout.first.val l N x f B h T S v y s d t)
variable {xs : List Arc} {ys : List Marker} (pos : Positions l N f xs ys m)
  (read : Decodes k W.layout.first.val l N f B h T J names pos)
  (mark : Option (Fin m))
open NearArc Target
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size)
variable (e : Enumerated xs) (small : ∀ z ∈ ys, Contacts.Sieve.Small.inside z)
variable (ord : Fin m ≃ ↥(A ∪ R))
variable (M : Fin 11 → Words.Mask) (cs : List (Code X))
variable (own : W.Owned) (sink : ∀ g ∈ R, (W.layout.atSite g).role.root = none)
  (ok : cs ∈ Donor.Codes.choices W.scheme (W.allMenus free M).reverse)
  (rows : Passing W k l N f B T t A J (xs:=xs) (ys:=ys) cs)
include own sink ok rows

theorem safe_slots (live : J.Nonempty)
    (ds : Design W l N f y R A pos ord) (roles : FirstRoles W l N f R A pos ord)
    (p : ↥T)
    (grid : ∀ r : Turn, r.val ∈ Paid.dates W.layout.first.val free M → r.val = 35 →
      Tips.Grid35 W k (unpack q (t p)).2 r q) (w : Fin m) :
    Tips.Interior44 (Event.path k (unpack q (t p)).2) (W.layout.atSite (ord w).val) := by
  have supp := support W k l N f free B T t A J M cs ok rows live
  refine Tips.interior W k _ q own _ cs A R (menu_ok W free M cs ok) rows.collected sink
    (fun r hr diff => grid r (paid_turn W free M r hr diff)) ?_ _ (ord w).property
  exact avoids_first W l N f free y R A pos ord M supp ds roles

theorem kept_slots (early : W.layout.first.val < 36) (p : ↥T)
    (late : ∀ r : Turn, r.val ∈ Paid.dates W.layout.first.val free M → r.val = 43 →
      Tips.LastBook W k (unpack q (t p)).2 r) (w : Fin m) :
    Tips.Retains (Event.path k (unpack q (t p)).2) (W.layout.atSite (ord w).val) := by
  refine Tips.retained W k _ early own _ cs A R (menu_ok W free M cs ok) rows.collected sink
    ?_ _ (ord w).property
  intro r hr last
  have diff : r ≠ W.layout.first := by
    intro eq
    rw [eq] at last
    omega
  exact late r (paid_turn W free M r hr diff) last
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.safe_slots
#print axioms MarkerTerms.Menus.Book.Run.kept_slots
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
