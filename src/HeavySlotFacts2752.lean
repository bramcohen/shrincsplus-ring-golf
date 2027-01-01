import HeavySlotPeak2752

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

structure Facts : Prop where
  early : W.layout.first.val < 36
  mode : Modes W k l N x f free B h T near univ early
  own : W.Owned
  listed : W.present k l N f B T
  lists : ∀ pair ∈ W.choices, Enumerated pair.1 ∧
    (∀ z ∈ pair.2, Contacts.Sieve.Small.inside z) ∧ (I.triple = true → pair.1 ∈ triples)
  positive : 0 < q
  load_eq : I.q = q
  edge : ∀ i j, W.edge i j = Destination.physicalEdge (W.layout.atSite i) (W.layout.atSite j)
  width : I.u = Event.width k
  tests : ∀ z, MiddleBook.test k z (l z) ≤ I.e
  menus : ∀ z ∈ line W.layout.first free (Paid.masks k l x f y),
    W.Coverage (q:=q) k (unpack q (t rep)).2 z
  grid : ∀ z : Turn, z.val ∈ Paid.dates W.layout.first.val free (Paid.masks k l x f y) →
    z.val = 35 → Tips.Grid35 W k (unpack q (t rep)).2 z q
  late : ∀ z : Turn, z.val ∈ Paid.dates W.layout.first.val free (Paid.masks k l x f y) →
    z.val = 43 → Tips.LastBook W k (unpack q (t rep)).2 z
  unique : ∀ i j, Ordinary W (W.layout.atSite i) → W.layout.atSite i = W.layout.atSite j → i = j
  ranks : ∀ pair ∈ W.choices, ∀ A : Finset X,
    (∀ i ∈ A, i ∈ W.footprint pair ∨ Ordinary W (W.layout.atSite i)) →
    ∃ (first : Pick pair.1 pair.2 ≃ ↥(W.footprint pair)) (sinks : Sinks (plan v k l f) N.val ≃ ↥rates.R),
      Representative W k l N f B T v y d t rates.R A rep D first sinks

variable (facts : Facts W k l N x f free B h T v y d t near rep I K V D rates)
include data facts in
theorem all_menus : W.physicalMenus k l N x f free B T y t := by
  intro p z hz
  exact move_menu W k (common_path W k l N x f B h T S v y s d t data rep p) z (facts.menus z hz)
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.all_menus
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
