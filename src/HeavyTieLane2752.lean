import HeavyTieTable2752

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
variable (tab : Table W k l N f B h T t b R A J names u pos)

include read slots in
theorem entries_eq (p : ↥T) (hp : p ∈ J)
    (z a : Fin 11) (i : Paid.Recovery.Rank l f z) (j : Paid.Recovery.Rank l f a)
    (day : u.date (pos.entry z i) = u.date (pos.entry a j))
    (eq : names p (pos.entry z i) = names p (pos.entry a j)) :
    pos.entry z i = pos.entry a j := by
  simp only [slots.ordinary,time] at day
  have same : z = a := Fin.ext (by omega)
  subst a
  have he := (read.entry p hp z i).trans (eq.trans (read.entry p hp z j).symm)
  have lane := ((h p.val.1).listing.names p.val.2 z).injective he
  exact congrArg (pos.entry z) (Sum.inl.inj (Sum.inr.inj lane))

include data read slots in
theorem near_entry (p : ↥T) (hp : p ∈ J) (w : Fin m)
    (z : Fin 11) (i : Paid.Recovery.Rank l f z)
    (day : u.date (pos.entry z i) = u.date w)
    (eq : names p (pos.entry z i) = names p w)
    (hn : Near k (unpack q (t p)).1 (unpack q (t p)).2 l f
        ((h p.val.1).listing.names p.val.2) (names p w) (u.date w)) : False := by
  let a : Lane (l z) (f z) := .inr (.inl i)
  have hb : prior ((y z).2 a).1 ∈ localBits z (l z) (f z) (Reference.word k x z) (y z) a := by
    simp [a,localBits,requested,ordinary]
  have trial := data.trial p
  exact Target.Owners.separate k _ _ l f _ _ _ v (Reference.word k x) y trial.ok
    trial.observed hn ⟨z,a,_,hb⟩
      (Prod.ext ((read.entry p hp z i).trans eq) ((slots.ordinary z i).symm.trans day))
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.entries_eq
#print axioms MarkerTerms.Menus.Book.Run.near_entry
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
