import HeavySlotModeEnd2752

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
variable (I : Uniform2752InteriorBandRates.Inputs) (D : X → ℕ)
open Sequence

structure Ground : Prop where
  data : Rows k W.layout.first.val l N x f B h T S v y s d t
  early : W.layout.first.val < 36
  mode : Modes W k l N x f free B h T near J early
  enum : Enumerated xs
  inside_all : ∀ z ∈ ys, Contacts.Sieve.Small.inside z
  own : W.Owned
  choice : (xs,ys) ∈ W.choices
  sink : ∀ i ∈ R, (W.layout.atSite i).role.root = none
  ok : cs ∈ Donor.Codes.choices W.scheme (W.allMenus free M).reverse
  rows : Passing W k l N f B T t A J (xs:=xs) (ys:=ys) cs
  live : J.Nonempty
  first_date : W.layout.first.val = I.j
  triple : I.triple = true → xs ∈ triples
  positive : 0 < q
  load_eq : I.q = q
  two : 2 ≤ I.u
  size : ∀ i, 1024 < I.u * 2^(W.layout.atSite i).role.date
  cut : ∀ i, D i ≤ I.q
  edge : ∀ i j, W.edge i j = Destination.physicalEdge (W.layout.atSite i) (W.layout.atSite j)
  wide : I.u = 16 ↔ k = 0
  width : I.u = Event.width k
  peak : ∀ p ∈ J, MiddleBand.peak k (unpack q (t p)).1 (unpack q (t p)).2
    (MiddleBand.survivors k (unpack q (t p)).1 (unpack q (t p)).2) ≤ I.e
  real : ∀ p ∈ J, ∀ i ∈ A ∪ R, Ledger.Physical (Event.path k (unpack q (t p)).2) W.layout.first
    (W.layout.atSite i)
  grid : ∀ p ∈ J, ∀ r : Turn, r.val ∈ Paid.dates W.layout.first.val free M → r.val = 35 →
    Tips.Grid35 W k (unpack q (t p)).2 r q
  late : ∀ p ∈ J, ∀ r : Turn, r.val ∈ Paid.dates W.layout.first.val free M → r.val = 43 →
    Tips.LastBook W k (unpack q (t p)).2 r
  unique : ∀ i ∈ A ∪ R, ∀ j ∈ A ∪ R, Ordinary W (W.layout.atSite i) →
    W.layout.atSite i = W.layout.atSite j → i = j

theorem collected_sub (eq : collect W.scheme W.allowedEdge cs = some A)
    (c : Code X) (hc : c ∈ cs) : W.scheme.sites c ⊆ A := by
  induction cs generalizing A with
  | nil => simp at hc
  | cons a rest ih =>
    rw [collect] at eq
    cases hrest : collect W.scheme W.allowedEdge rest with
    | none => simp [hrest] at eq
    | some U =>
      simp only [hrest,Option.bind] at eq
      split at eq
      · rw [← Option.some.inj eq]
        rcases List.mem_cons.mp hc with rfl|later
        · exact subset_union_right
        exact (ih U hrest later).trans subset_union_left
      contradiction
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.collected_sub
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
