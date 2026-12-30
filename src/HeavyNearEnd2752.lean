import HeavyNearJoin2752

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
variable (a : Pick xs ys) (j : Fin 6) (day : Fin m → ℕ)
include data

theorem actual_core (p : ↥T) :
    (Reentry.draw k (unpack q (t p)).2).1 = x := by
  obtain ⟨_,mem⟩ := (data.trial p).residual
  exact congrFun (mem_filter.mp mem).2.1 (.inl ())

theorem marked_end (group : Marked W k l N x f B h T J names pos a j u.date)
    (p : ↥T) (hp : p ∈ J) (i : Fin 9) (hi : i.val = j.val) :
    EndCase W k l N f B h T t b R A J names u p (pos.marker a) i := by
  refine ⟨by omega,group.early,.inl ⟨?_,?_⟩⟩
  · unfold zeroPrefix
    rw [hi,actual_core W k l N x f B h T S v y s d t data]
    exact group.zero
  exact marked_near W k l N x f B h T S v y s d t J names data pos a j u.date group p hp

theorem waived_end (hj : W.layout.first.val < 36) (p : ↥T)
    (z : Fin 11) (c : Fin 4) (g : FreeKey)
    (caseFree : freeCase k W.layout.first.val l N x hj p.val.1.val z c g)
    (mask : Fin 11 → Words.Mask)
    (roots : ∀ r j, (W.layout.atSite (u.p r).val).role.root = some j →
      j = W.layout.first ∨ j.val ∈ Paid.dates W.layout.first.val (atOne z (some c)) mask)
    (w : Fin m) (i : Fin 9) (hi : i.val = g.1.val) :
    EndCase W k l N f B h T t b R A J names u p w i := by
  obtain ⟨_,one,clock⟩ := caseFree
  have early : time z c < 44 := by unfold time; omega
  let j' : BandSites.Slot := ⟨time z c,early⟩
  refine ⟨by omega,hj,.inr ⟨g.2.val,by omega,j',?_,?_,?_⟩⟩
  · change time z c = _
    omega
  · rw [actual_core W k l N x f B h T S v y s d t data]
    exact one
  intro r hr
  rcases roots r j' hr with same|paid
  · have he : time z c = W.layout.first.val := congrArg Fin.val same
    omega
  have bad := ((Paid.mem W.layout.first.val (atOne z (some c)) mask z c).mp paid).2.1
  exact bad (by simp [atOne])
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.actual_core
#print axioms MarkerTerms.Menus.Book.Run.marked_end
#print axioms MarkerTerms.Menus.Book.Run.waived_end
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
