import HeavyRunSlots2752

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

include data read slots in
theorem find_slot (p : ↥T) (hp : p ∈ J) (i : Fin q) (r : ℕ) (hr : r < 44)
    (off : ¬ center k (t p) i r) (on : center k (t p) i (r+1)) :
    ∃ w, names p w = i ∧ u.date w = r ∧ enabled l N f pos mark w := by
  obtain ⟨z,j,rfl⟩ := coordinate r hr
  have next : center k (t p) i (4*z.val+(j.val+1)) := by
    rw [← Nat.add_assoc]
    exact on
  obtain ⟨a,e⟩ := participant W k l N x f B h T S v y s d t data p i z _ (by omega) next
  have obs := (data.trial p).observed z a
  rw [e] at obs
  have start := start_val k l N x f B T y t p i z j a obs off on
  have ok := (mem_product.mp (Fintype.mem_piFinset.mp
    (mem_filter.mp ((data.trial p).ok z)).1 a)).1
  rcases a with a|(a|a)
  · have eq : ((y z).2 (.inl a)).1 = 0 := mem_singleton.mp ok
    rw [start] at eq
    exact False.elim (by simp [enter,Fin.ext_iff] at eq)
  · refine ⟨pos.entry z a,(read.entry p hp z a).symm.trans e,?_,.inr ⟨z,a,rfl⟩⟩
    rw [slots.ordinary,start]
    simp [time,prior,enter,Nat.mod_eq_of_lt j.isLt]
  have eq : ((y z).2 (.inr (.inr a))).1 = enter ((f z).getD 0) := mem_singleton.mp ok
  have same : (f z).getD 0 = j := by
    have vj := congrArg Fin.val (eq.symm.trans start)
    simp only [enter,Fin.val_succ] at vj
    exact Fin.ext (by omega)
  obtain ⟨w,mk,hw,hw'⟩ := slots.forced p hp z a
  exact ⟨w,hw.trans e,by rw [hw',same],.inl mk⟩

include data read slots in
theorem arrivals : Entries W k l N f B T t b R A J names u
    (finish W k l N f B T t b R A J names u pos mark) := by
  intro p hp i r hr off on
  obtain ⟨w,hw,date,active⟩ := find_slot W k l N x f B h T S v y s d t b R near A J names
    u data pos read mark slots p hp i r hr off on
  exact ⟨w,hw,date,by rw [finish,if_pos active,hw,date]⟩
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.find_slot
#print axioms MarkerTerms.Menus.Book.Run.arrivals
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
