import HeavyRunTransfer2752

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
variable (sorted : Monotone u.date) (w : Fin m) (p a : ↥T) (hp : p ∈ J) (ha : a ∈ J)
  (pre : Log.pre w.val (names p) = Log.pre w.val (names a))

def receivesAt (trial : Trials (Fin q)) (date dst : ℕ) :=
  ∃ z : Bool, if z then distant (Event.path k (unpack q trial).2) date dst
    else normalTarget (Event.path k (unpack q trial).2) date dst

include data slots read sorted hp ha pre in
theorem price_le (i : Fin q) (dst : ℕ) (dest : receivesAt k (t p) (u.date w) dst) :
    price k (t p) i (u.date w) dst ≤ price k (t a) i (u.date w) dst := by
  by_cases nz : price k (t p) i (u.date w) dst = 0
  · rw [nz]
    exact nonneg _ _ _ _ _
  obtain ⟨r,dr,eq⟩ := witness _ _ _ _ _ nz
  obtain ⟨z,hz⟩ := dest
  have old := prior_block k (t p) i (u.date w) dst z hz r dr (eq ▸ nz)
  obtain ⟨hr,c,out⟩ := dr
  obtain ⟨ca,bit⟩ := copy_center W k l N x f B h T S v y s d t b R near A J names u data pos read mark slots sorted w p a hp ha pre i r hr (by omega) c
  have same (s' : ℕ) (hs : s' ≤ 44) :
      (Event.path k (unpack q (t p)).2).site s' = (Event.path k (unpack q (t a)).2).site s' :=
    (target_site W k l N x f B h T S v y s d t data p s' hs).trans
      (target_site W k l N x f B h T S v y s d t data a s' hs).symm
  have curr : (Event.path k ((unpack q (t p)).1 i)).site r =
      (Event.path k ((unpack q (t a)).1 i)).site r := by
    unfold center at c ca
    exact c.trans ((same r hr.le).trans ca.symm)
  have next : (Event.path k ((unpack q (t p)).1 i)).site (r+1) =
      (Event.path k ((unpack q (t a)).1 i)).site (r+1) := by
    rw [Path.follows,Path.follows,curr]
    exact congrArg _ bit
  unfold center at out
  rw [next,same _ hr] at out
  rw [eq,departure,next]
  exact charge k (t a) i (u.date w) dst r ⟨hr,ca,out⟩

include data slots read sorted hp ha pre in
theorem price_eq (dst : ℕ) (left : receivesAt k (t p) (u.date w) dst)
    (right : receivesAt k (t a) (u.date w) dst) (i : Fin q) :
    price k (t p) i (u.date w) dst = price k (t a) i (u.date w) dst :=
  le_antisymm (price_le W k l N x f B h T S v y s d t b R near A J names u data pos read mark slots sorted w p a hp ha pre i dst left)
    (price_le W k l N x f B h T S v y s d t b R near A J names u data pos read mark slots sorted w a p ha hp pre.symm i dst right)
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.price_le
#print axioms MarkerTerms.Menus.Book.Run.price_eq
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
