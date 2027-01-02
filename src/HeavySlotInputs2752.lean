import HeavySlotFacts2752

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
open Target
variable (rep p : ↥T)
variable (I : Uniform2752InteriorBandRates.Inputs) (K : Uniform2752InteriorBandRates.Consts)
  (V : Ledger.Vectors I.j) (D : X → ℕ) {G : ℚ}
  (rates : W.Rates I K V D k (unpack q (t rep)).1 (unpack q (t rep)).2
    v f free (Paid.masks k l x f y) N.val G)
open _root_.Uniform2752.Heavy.Middle.Contact (Sinks)
variable (facts : Facts W k l N x f free B h T v y d t near rep I K V D rates) (cs : List (Code X))
include data facts

theorem common_ground
    (ok : cs ∈ Donor.Codes.choices W.scheme (W.allMenus free (Paid.masks k l x f y)).reverse)
    (choice : (xs,ys) ∈ W.choices)
    (rows : Passing W k l N f B T t A J (xs:=xs) (ys:=ys) cs) (live : J.Nonempty) :
    Ground W k l N x f free B h T S v y s d t rates.R near A J (xs:=xs) (ys:=ys)
      (Paid.masks k l x f y) cs I D := by
  obtain ⟨enum,inside_all,triple⟩ := facts.lists _ choice
  refine ⟨data,facts.early,restrict_modes W k l N x f free B h T near J facts.early facts.mode,
    enum,inside_all,facts.own,choice,W.sinks_free I K V D k _ _ v f free _ rates,ok,rows,live,
    rates.selects.start,triple,facts.positive,facts.load_eq,rates.pos.u,rates.live,rates.deduct,
    facts.edge,wide_iff k I.u facts.width,facts.width,?_,?_,?_,?_,?_⟩
  · exact fun p _ => row_peak W k l N x f B h T S v y s d t data p I.e facts.tests
  · exact fun p _ i _ => all_real W k l N x f free B h T S v y s d t data rep p I K V D rates i
  · exact fun p _ z hz he => move_grid W k (common_path W k l N x f B h T S v y s d t data rep p) z (facts.grid z hz he)
  · exact fun p _ z hz he => move_last W k (common_path W k l N x f B h T S v y s d t data rep p) z (facts.late z hz he)
  exact fun i _ j _ => facts.unique i j

theorem common_ranks (choice : (xs,ys) ∈ W.choices)
    (rows : Passing W k l N f B T t A J (xs:=xs) (ys:=ys) cs) (live : J.Nonempty)
    (ok : cs ∈ Donor.Codes.choices W.scheme (W.allMenus free (Paid.masks k l x f y)).reverse) :
    ∃ (first : Pick xs ys ≃ ↥(W.footprint (xs,ys))) (sinks : Sinks (plan v k l f) N.val ≃ ↥rates.R),
      Ranked W k l N f B T v y d t rates.R A J D first sinks := by
  have supp := support W k l N f free B T t A J _ cs ok rows live
  obtain ⟨first,sinks,r⟩ := facts.ranks _ choice A (fun i hi => (supp i hi).imp_right And.left)
  exact ⟨first,sinks,all_ranked W k l N x f B h T S v y s d t rates.R A J data rep D first sinks r⟩
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.common_ground
#print axioms MarkerTerms.Menus.Book.Run.common_ranks
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
