import HeavyRunRead2752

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

def Entries := ∀ p ∈ J, ∀ i r, r < 44 → ¬ center k (t p) i r → center k (t p) i (r+1) →
  ∃ w, names p w = i ∧ u.date w = r ∧ endAt (center k (t p) i) (r+1) ≤ release p w

include data in
theorem reserve (ent : Entries W k l N f B T t b R A J names u release)
    (p : ↥T) (hp : p ∈ J) (z : Fin 11) (a : Lane (l z) (f z)) (j : Fin 4)
    (hj : j ∈ localBits z (l z) (f z) (Reference.word k x z) (y z) a) :
    let i := (h p.val.1).listing.names p.val.2 z a
    InRange u (names p) i (release p) S (endAt (center k (t p) i) 0) (time z j) := by
  let i := (h p.val.1).listing.names p.val.2 z a
  have hi : time z j < 44 := by unfold time; omega
  rcases classify k v z (l z) (f z) _ (y z) a _ _ i ((data.trial p).ok z)
      ((data.trial p).observed z a) j hj with ⟨c,_⟩|⟨_,hit,_⟩
  · exact cover W k l N f B T S b R A J names u release (center k (t p) i) p i
      (initial W k l N x f B h T S v y s d t data p i) (ent p hp i) _ hi c
  obtain ⟨_,off,on⟩ := mem_filter.mp hit
  obtain ⟨w,e,g,bound⟩ := ent p hp i _ hi off on
  have lower := (spec (center k (t p) i) (time z j+1) hi).1
  exact .inr ⟨w,e,g.le,lower.trans bound⟩

include data in
theorem central_span (p : ↥T) (i : Fin q) (lo : ℕ) (hl : lo ≤ 44) :
    W.ReadSpan k l N x f B h T y J names p i lo (endAt (center k (t p) i) lo) := by
  have hs := spec (center k (t p) i) lo hl
  refine ⟨hs.1,hs.2.1.trans (by decide),?_⟩
  intro r lr rh
  exact .inl (local_read W k l N x f B h T S v y s d t data p i r (rh.trans_le hs.2.1)
    (inside _ lo r lr rh hl))
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.reserve
#print axioms MarkerTerms.Menus.Book.Run.central_span
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
