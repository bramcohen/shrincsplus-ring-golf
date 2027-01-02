import HeavyRunZero2752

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
open Register
variable (loc : W.Located k l N f B T t b R A J names u)
  (I : Uniform2752InteriorBandRates.Inputs)

include data slots read loc in
theorem charges (sorted : Monotone u.date) (width : I.u = 16 ↔ k = 0)
    (bound : ∀ p ∈ J, MiddleBand.peak k (unpack q (t p)).1 (unpack q (t p)).2
      (MiddleBand.survivors k (unpack q (t p)).1 (unpack q (t p)).2) ≤ I.e) :
    Exits W J names I A R u.p k (fun p => (unpack q (t p)).1) (fun p => (unpack q (t p)).2)
      (centralCost W k l N f B T t b R A J names u) (credit W names I A R u.p mark) := by
  refine ⟨width,bound,?_,?_,?_,?_,?_,?_⟩
  · exact fun p hp w => Ledger.receive_of_role _ _ _ (loc.physical p hp w)
  · intro w p hp i nz
    obtain ⟨r,⟨_,on,off⟩,eq⟩ := witness k (t p) i (u.date w)
      (W.layout.atSite (u.p w).val).point.val nz
    refine ⟨r,on,off,?_⟩
    exact eq.trans (by rw [departure,loc.date] <;> rfl)
  · exact fun w p _ => credit_sum W names I A R u.p mark w p
  · exact fun w p _ i => nonneg k (t p) i (u.date w) (W.layout.atSite (u.p w).val).point.val
  · exact fun w p _ i => credit_nn W names I A R u.p mark w p i
  intro w p hp a ha pre
  have left := central_local W k l N x f B h T S v y s d t b R near A J names u data pos
    read mark slots sorted loc w p hp a ha pre
  have right := credit_local W J names I A R u.p mark w p hp a ha pre
  funext i
  exact congrArg₂ (· + ·) (congrFun left i) (congrFun right i)
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.charges
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
