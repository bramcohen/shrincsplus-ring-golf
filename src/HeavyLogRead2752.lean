import HeavyLogPosition2752
import HeavyCarryForced2752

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
def ReadSpan (p : ↥T) (i : Fin q) (lo hi : ℕ) :=
  lo ≤ hi ∧ hi ≤ 45 ∧ ∀ r, lo ≤ r → r < hi →
    (∃ (z : Fin 11) (a : Lane (l z) (f z)) (c : Fin 4),
      (h p.val.1).listing.names p.val.2 z a = i ∧ time z c = r ∧
      c ∈ localBits z (l z) (f z) (Reference.word k x z) (y z) a) ∨
    (∃ bit, ∀ w ∈ J, names w = names p → direction k (tapes k l N f B T w i) r = bit)

variable {xs : List Arc} {ys : List Marker} (pos : Positions l N f xs ys m)
  (data : Rows k W.layout.first.val l N x f B h T S v y s d t)
  (read : Decodes k W.layout.first.val l N f B h T J names pos)
  (pl : Placement k W.layout.first.val l N f B h T J names pos)

include data read pl in
theorem span_fixed (p : ↥T) (hp : p ∈ J) (i : Fin q) (lo hi : ℕ)
    (span : W.ReadSpan k l N x f B h T y J names p i lo hi) :
    fixed k lo hi (imageAt k l N f B T J names (names p) i) := by
  have forced := same_forced k W.layout.first.val l N f B h T J names pos pl
  apply Paid.Carry.interval k W.layout.first.val l N x f B h T S v y s d t J names
    pos data read forced p hp i lo hi
  intro r lr rh
  rcases span.2.2 r lr rh with leg|⟨c,common⟩
  · exact Or.inl leg
  refine Or.inr ⟨c,?_⟩
  intro a ha
  obtain ⟨w,hw,e,rfl⟩ := from_image k l N f B T J names (names p) i ha
  exact common w hw e
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.span_fixed
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
