import HeavyNearNormal2752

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
variable (i : Fin xs.length) (e : Enumerated xs) (tag : nearTag xs = j.val+1)
  (na : Contacts.Sieve.Large.Direct.near (xs.get i))
  (hj : W.layout.first.val < 36) (date : day (pos.marker (.inl i)) = W.layout.first.val+1+j.val)
  (live : J.Nonempty)

include read e tag na date live in
theorem forced_slot (z : Fin 11) (c : Fin 4)
    (form : f = atOne z (some c))
    (g : ∀ p ∈ J, forceCase k W.layout.first.val l N x hj p.val.1.val z c j)
    (comp : ∀ p ∈ J, ∃ l', Named p.val.1.val.2.2 j.val l' ∧
      (h p.val.1).forced = singletonAt l' z) :
    Marked W k l N x f B h T J names pos (.inl i) j day := by
  obtain ⟨p,hp⟩ := live
  obtain ⟨_,zero,clock,_⟩ := g p hp
  have dt : day (pos.marker (.inl i)) = time z c := by omega
  have identity := name_eq W k l N f B h T J names pos read j i e tag na
  refine ⟨hj,date,zero,?_,.inr ⟨z,?_,?_⟩⟩
  · intro r hr
    obtain ⟨label,named,_⟩ := comp r hr
    rw [← identity r hr label named]
    exact named
  · have ec : (f z).getD 0 = c := by rw [form,atOne,if_pos rfl] <;> rfl
    rw [ec,dt]
  intro r hr
  obtain ⟨label,named,eq⟩ := comp r hr
  obtain ⟨_,_,_,l',other,join⟩ := g r hr
  rw [identity r hr label named] at eq
  rw [identity r hr l' other] at join
  exact ⟨eq,by rw [dt]; exact join⟩
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.forced_slot
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
