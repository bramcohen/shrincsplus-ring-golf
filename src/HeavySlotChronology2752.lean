import HeavySlotRanks2752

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
variable (g : Ground W k l N x f free B h T S v y s d t R near A J (xs:=xs) (ys:=ys) M cs I D)
open _root_.Uniform2752.Heavy.Middle.Contact (Sinks)
variable (first : Pick xs ys ≃ ↥(W.footprint (xs,ys)))
  (sinks : Sinks (plan v k l f) N.val ≃ ↥R)

include g in
theorem physical_chronology (dis : Disjoint A R) (occ : front (xs,ys) ∈ cs)
    (ranked : Ranked W k l N f B T v y d t R A J D first sinks) :
    W.Chronology k l N x f B h T S y t (Ledger.basis I W.layout D) R near A (xs,ys) J := by
  obtain ⟨order,sorted⟩ := Sequence.order W D (A ∪ R) I.q g.cut
  have sub : W.footprint (xs,ys) ⊆ A := collected_sub W A cs g.rows.collected _ occ
  let sink := sortedSinks k l N f v y R sinks
  have sites := sink_sites W k l N f v y R sinks ranked.guards ranked.arrivals
  have ds := design W l N f y R A order first sub sink dis sites
  obtain ⟨ranks⟩ := ranked.frontRank
  have cls := classes W k l N f v y R A order first sub sinks D sites ranks
    ranked.other ranked.zero ranked.ded
  have roles := ranked_roles W k l N f B T v y d t R A J order D first sinks ranked sub sink
  have pins := ranked_pins W k l N f B T v y d t R A J order D first sinks ranked sub sink
  refine ordered_chronology W k l N x f free B h T S v y s d t R near A J
    (positions W l N f R A order first sub sink) order M cs I D g ds roles pins sorted cls ?_
  intro p hp i
  simp only [positions,right_at]
  exact ranked.align p hp i
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.physical_chronology
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
