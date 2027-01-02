import HeavyRunArrival2752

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

include read slots in
theorem single (p : ↥T) (hp : p ∈ J) (w : Fin m) (hw : enabled l N f pos mark w) :
    u.date w < 44 ∧ W.ReadSpan k l N x f B h T y J names p (names p w)
      (u.date w) (u.date w+1) := by
  rcases hw with mk|⟨z,i,rfl⟩
  · have lt := slots.early w mk
    refine ⟨lt,by omega,by omega,?_⟩
    intro r lo hi
    rw [show r = u.date w by omega]
    exact .inr (slots.fixed w mk p hp)
  have date := slots.ordinary z i
  have lt : u.date (pos.entry z i) < 44 := by rw [date]; unfold time; omega
  refine ⟨lt,by omega,by omega,?_⟩
  intro r lo hi
  refine .inl ⟨z,.inr (.inl i),prior ((y z).2 (.inr (.inl i))).1,
    read.entry p hp z i,by omega,?_⟩
  simp [localBits,requested,ordinary]

include data read slots in
theorem live_span (p : ↥T) (hp : p ∈ J) (w : Fin m) :
    W.ReadSpan k l N x f B h T y J names p (names p w)
      (u.date w) (finish W k l N f B T t b R A J names u pos mark p w) := by
  rw [finish]
  split
  · rename_i hw
    obtain ⟨lt,first⟩ := single W k l N x f B h T y t b R near A J names u pos read mark
      slots p hp w hw
    have tail := central_span W k l N x f B h T S v y s d t J names data p (names p w)
      (u.date w+1) lt
    refine ⟨first.1.trans tail.1,tail.2.1,?_⟩
    intro r lo hi
    rcases lt_or_ge r (u.date w+1) with l|l
    · exact first.2.2 r lo l
    exact tail.2.2 r l hi
  exact ⟨le_rfl,slots.limit w,fun _ lo hi => False.elim (hi.not_ge lo)⟩
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.single
#print axioms MarkerTerms.Menus.Book.Run.live_span
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
