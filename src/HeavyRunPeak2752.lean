import HeavyRunRequired2752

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
variable (a : Trials (Fin q)) (i : Fin q) (date dst : ℕ)

def diverged (r : ℕ) := r < 44 ∧ center k a i r ∧ ¬ center k a i (r+1)

def departure (r : ℕ) : Leg :=
  ⟨r+1,date,((Event.path k ((unpack q a).1 i)).site (r+1)).val,dst⟩

def options :=
  insert (0 : ℚ) (((range 44).filter (diverged k a i)).image
    fun r => (departure k a i date dst r).delta)

def price := (options k a i date dst).max' ⟨0,mem_insert_self ..⟩

theorem nonneg : 0 ≤ price k a i date dst :=
  le_max' _ _ (mem_insert_self ..)

theorem charge (r : ℕ) (h : diverged k a i r) :
    (departure k a i date dst r).delta ≤ price k a i date dst :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _
    (mem_filter.mpr ⟨mem_range.mpr h.1,h⟩)))

theorem witness (nz : price k a i date dst ≠ 0) :
    ∃ r, diverged k a i r ∧ price k a i date dst = (departure k a i date dst r).delta := by
  have m : price k a i date dst ∈ options k a i date dst := max'_mem _ _
  obtain ⟨r,hr,e⟩ := mem_image.mp ((mem_insert.mp m).resolve_left nz)
  exact ⟨r,(mem_filter.mp hr).2,e.symm⟩

theorem prior_block (z : Bool)
    (dest : if z then distant (Event.path k (unpack q a).2) date dst
      else normalTarget (Event.path k (unpack q a).2) date dst)
    (r : ℕ) (h : diverged k a i r) (nz : (departure k a i date dst r).delta ≠ 0) :
    r+10 ≤ date := by
  have adj := NearArc.central_release (Event.path k (unpack q a).2)
    (Event.path k ((unpack q a).1 i)) r date dst h.2.1
  have lag := release_low _ (departure k a i date dst r) adj z dest nz
  change (if z then 9 else 10) ≤ date-(r+1) at lag
  split at lag <;> omega
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.nonneg
#print axioms MarkerTerms.Menus.Book.Run.charge
#print axioms MarkerTerms.Menus.Book.Run.witness
#print axioms MarkerTerms.Menus.Book.Run.prior_block
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
