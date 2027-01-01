import HeavyRunLedger2752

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

theorem far_normal (p : Path) (r dst : ℕ) (h : normalTarget p r dst) :
    distant p r dst := by
  obtain ⟨a,g,⟨z,hz,e⟩,rfl,hg⟩ := h
  have lo : bitWord p a g < 2^g := small _ _
  have hi : (2:ℕ)^g ≤ 512 := Nat.pow_le_pow_right (by decide) hg
  refine ⟨1024+z-bitWord p a g,by omega,by omega,?_⟩
  rw [position p a g,Nat.mod_add_mod,e]
  exact congrArg (· % 2049) (by omega)

theorem far (a : Trials (Fin q)) (r dst : ℕ) (h : receivesAt k a r dst) :
    distant (Event.path k (unpack q a).2) r dst := by
  obtain ⟨z,hz⟩ := h
  cases z
  · exact far_normal _ _ _ hz
  exact hz

theorem apart (p : Path) (r dst : ℕ) (h : distant p r dst)
    (nearby : ∃ z ≤ 2, (dst+1)%2049 = ((p.site r).val+z)%2049) : False := by
  obtain ⟨z,hz,eq⟩ := nearby
  obtain ⟨v,lo,hi,e⟩ := h
  omega

theorem centered (p : Path) (r dst : ℕ) (h : distant p r dst)
    (eq : dst = (p.site r).val) : False :=
  apart p r dst h ⟨1,by decide,by rw [eq]⟩
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.far_normal
#print axioms MarkerTerms.Menus.Book.Run.far
#print axioms MarkerTerms.Menus.Book.Run.apart
#print axioms MarkerTerms.Menus.Book.Run.centered
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
