import HeavySlotTable2752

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
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size)
variable (e : Enumerated xs) (small : ∀ z ∈ ys, Contacts.Sieve.Small.inside z)
variable (ord : Fin m ≃ ↥(A ∪ R))
variable (M : Fin 11 → Words.Mask) (cs : List (Code X))

theorem from_menu (ts : List Turn) (codes : List (Code X))
    (ok : codes ∈ Donor.Codes.choices W.scheme (ts.map W.menu)) (c : Code X) (hc : c ∈ codes) :
    ∃ r ∈ ts, c ∈ (W.menu r).picks := by
  induction ts generalizing codes with
  | nil =>
    simp only [List.map_nil,Donor.Codes.choices,mem_singleton] at ok
    subst codes
    simp at hc
  | cons r rs ih =>
    rw [List.map_cons,Donor.Codes.choices] at ok
    obtain ⟨⟨a,rest⟩,pair,rfl⟩ := mem_image.mp ok
    obtain ⟨pick,tail⟩ := mem_product.mp pair
    change c ∈ a :: rest at hc
    rcases List.mem_cons.mp hc with rfl|later
    · exact ⟨r,List.mem_cons_self,pick⟩
    obtain ⟨v,hv,mem⟩ := ih rest tail later
    exact ⟨v,List.mem_cons_of_mem r hv,mem⟩

def turns := (whole W.layout.first free M).reverse

theorem menu_ok (ok : cs ∈ Donor.Codes.choices W.scheme (W.allMenus free M).reverse) :
    cs ∈ Donor.Codes.choices W.scheme ((turns W free M).map W.menu) := by
  simpa only [turns,whole,List.map_reverse,List.map_append,List.map_cons,allMenus] using ok

theorem paid_turn (r : Turn) (hr : r ∈ turns W free M) (diff : r ≠ W.layout.first) :
    r.val ∈ Paid.dates W.layout.first.val free M := by
  apply (on_line W.layout.first free M r).mp
  simp only [turns,whole,List.mem_reverse,List.mem_append,List.mem_cons,diff,false_or] at hr
  exact List.mem_append.mpr hr
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.from_menu
#print axioms MarkerTerms.Menus.Book.Run.menu_ok
#print axioms MarkerTerms.Menus.Book.Run.paid_turn
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
