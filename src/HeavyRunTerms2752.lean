import HeavyRunGuard2752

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
variable (slots : Slots W k l N f B h T y t b R near A J names u pos mark)
variable (loc : W.Located k l N f B T t b R A J names u)
open Register
variable (I : Uniform2752InteriorBandRates.Inputs)

structure LayoutRules : Prop where
  strict : ∀ p ∈ J, ∀ r w, r < w → names p r = names p w → u.date r < u.date w
  origin : ∀ r, mark = some r → ∀ p ∈ J, atSource k (t p) (names p r) (u.date r)
  age : ∀ r, mark = some r → ∃ a, u.date r = I.j+1+a ∧ a ≤ if I.triple then 1 else 5
  passive : ∀ r, ¬ enabled l N f pos mark r →
    (∃ j, pos.guard j = r ∧ u.date r = 44) ∨
    ((u.p r).val ∈ A ∧ ∃ a, (W.layout.atSite (u.p r).val).role.root = some a)

structure PaidSteps : Prop where
  regular : ∀ p ∈ J, ∀ w, centralCost W k l N f B T t b R A J names u w p (names p w) ≤
    Visits.extra u (names p) w
  bonus : ∀ p ∈ J, ∀ r w, mark = some r → r < w → names p r = names p w →
    allowance W I A R u.p w ≤ Visits.extra u (names p) w
  edge : ∀ p ∈ J, ∀ r w, Next (names p) (names p w) r w → (u.p r).val ∈ A →
    ∀ a, (W.layout.atSite (u.p r).val).role.root = some a →
    (Ledger.connection (W.layout.atSite (u.p r).val) (W.layout.atSite (u.p w).val)).delta ≤
      Visits.extra u (names p) w

variable (paid : PaidSteps W k l N f B T t b R A J names u mark I)
include data loc paid in
theorem first_gap (p : ↥T) (hp : p ∈ J) (i : Fin q) (hi : i ∈ S)
    (w : Fin m) (first : First (names p) i w) :
    Gap k u (names p) (tapes k l N f B T p i) (endAt (center k (t p) i) 0) w := by
  have c := home W k l N x f B h T S v y s d t data p i hi
  exact tape_gap W k l N x f B h T S v y s d t b R A J names u data loc p hp i w
    first.1 0 (by decide) (Nat.zero_le _) (fun n => False.elim (n c))
    (by rw [← first.1]; exact paid.regular p hp w)
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.first_gap
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
