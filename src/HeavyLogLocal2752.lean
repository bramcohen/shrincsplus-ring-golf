import HeavyLogRead2752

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
structure Segments : Prop where
  live : ∀ p ∈ J, ∀ w,
    W.ReadSpan k l N x f B h T y J names p (names p w) (u.date w) (release p w)
  initial : ∀ p ∈ J, ∀ i ∈ S,
    W.ReadSpan k l N x f B h T y J names p i 0 (start p i)
  gap : ∀ p ∈ J, ∀ i v w, Next (names p) i v w →
    Gap k u (names p) (tapes k l N f B T p i) (release p v) w
  entry : ∀ p ∈ J, ∀ i ∈ S, ∀ w, First (names p) i w →
    Gap k u (names p) (tapes k l N f B T p i) (start p i) w

variable {xs : List Arc} {ys : List Marker} (pos : Positions l N f xs ys m)
  (data : Rows k W.layout.first.val l N x f B h T S v y s d t)
  (read : Decodes k W.layout.first.val l N f B h T J names pos)
  (pl : Placement k W.layout.first.val l N f B h T J names pos)
  (loc : W.Located k l N f B T t b R A J names u)
  (seg : W.Segments k l N x f B h T S y b R A J names u release start)

include data read pl loc seg in
theorem local_visits (p : ↥T) (hp : p ∈ J) (i : Fin q) :
    LocalVisits k u (names p) i false (imageAt k l N f B T J names (names p) i)
      (tapes k l N f B T p i) (release p) S (start p i) := by
  have bits := W.span_fixed k l N x f B h T S v y s d t J names pos data read pl p hp
  refine ⟨⟨?_,seg.gap p hp i⟩,?_,seg.entry p hp i⟩
  · intro w eq
    subst i
    have span := seg.live p hp w
    exact ⟨span.1,span.2.1,
      W.fixed_point k l N x f B h T S v y s d t b R A J names u data loc p hp w,
      bits _ _ _ span⟩
  intro hi
  have span := seg.initial p hp i hi
  exact ⟨span.1,span.2.1,at_zero k _ _ x S i hi
    (Paid.Carry.hit k l N f B T J names p hp i)
    (Paid.Carry.supported k W.layout.first.val l N x f B h T S v y s d t J names data _ i),
    bits _ _ _ span⟩
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.local_visits
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
