import HeavyRunTerms2752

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
  (paid : PaidSteps W k l N f B T t b R A J names u mark I)
  (rules : LayoutRules W k l N f B T t b R A J names u pos mark I)
include data read slots loc paid rules in
theorem next_gap (p : ↥T) (hp : p ∈ J) (i : Fin q) (r w : Fin m)
    (next : Next (names p) i r w) :
    Gap k u (names p) (tapes k l N f B T p i) (finish W k l N f B T t b R A J names u pos mark p r) w := by
  have last := next.2.1
  rw [← last] at next ⊢
  have eq := next.1
  have lt := next.2.2.1
  have old := rules.strict p hp r w lt eq
  rw [finish]
  split
  · rename_i active
    have early := (single W k l N x f B h T y t b R near A J names u pos read mark slots
      p hp r active).1
    rw [eq]
    refine tape_gap W k l N x f B h T S v y s d t b R A J names u data loc p hp _ w rfl
      (u.date r+1) early old ?_ (paid.regular p hp w)
    intro off
    have mk := only_mark W k l N x f B h T S v y s d t b R near A J names u data pos read mark slots p hp r active (by rw [eq]; exact off)
    obtain ⟨age,date,limit⟩ := rules.age r mk
    have src := rules.origin r mk p hp
    rw [eq] at src
    have im := immediate_pay k (t p) (names p w) (u.date r) I src age date limit
      (W.layout.atSite (u.p w).val) (Ledger.receive_of_role _ _ _ (loc.physical p hp w))
      _ (paid.bonus p hp r w mk lt eq)
    rw [loc.date w]
    exact im off
  rename_i passive
  rcases rules.passive r passive with ⟨j,e,day⟩|⟨mem,a,root⟩
  · subst r
    exact False.elim (guard_last W k l N x f B h T S v y s d t b R A J names u
      data pos read loc p hp j w day old eq)
  exact edge_gap W k l N x f B h T S v y s d t b R A J names u data loc p hp r w eq old
    (paid.edge p hp r w next mem a root)
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.next_gap
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
