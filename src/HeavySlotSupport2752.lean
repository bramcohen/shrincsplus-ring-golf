import HeavySlotSource2752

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

def Support (pair : PairKey) :=
  ∀ g ∈ A, g ∈ W.footprint pair ∨
    (Ordinary W (W.layout.atSite g) ∧ ∃ r ∈ turns W free M,
      (W.layout.atSite g).role.root = some r)

theorem ordinary_pick (r : Turn) (diff : r ≠ W.layout.first)
    (c : Code X) (hc : c ∈ (W.menu r).picks) (g : X) (mem : g ∈ W.scheme.sites c) :
    Ordinary W (W.layout.atSite g) ∧ (W.layout.atSite g).role.root = some r := by
  change c ∈ W.picks r at hc
  rw [picks,if_neg diff] at hc
  obtain ⟨U,hU,rfl⟩ := mem_image.mp hc
  change g ∈ U at mem
  have rt : (W.layout.atSite g).role.root = some r := W.layout.owner hU mem
  refine ⟨⟨⟨⟨r,?_⟩,by simp [rt,diff]⟩,by simp [rt]⟩,rt⟩
  have valid := W.layout.member.mp hU
  rw [BandSites.Layout.valid,if_neg diff] at valid
  rcases valid with ⟨i,rfl,h⟩|⟨_,_,all⟩
  · rw [mem_singleton] at mem
    subst i
    exact h.imp_right (fun ho => .inr (.inl ho))
  exact .inr (.inr (.inr (all g mem)))

theorem support (ok : cs ∈ Donor.Codes.choices W.scheme (W.allMenus free M).reverse)
    (rows : Passing W k l N f B T t A J (xs:=xs) (ys:=ys) cs) (live : J.Nonempty) :
    Support W free A M (xs,ys) := by
  intro g hg
  obtain ⟨c,hc,mem⟩ := Sequence.among W cs A rows.collected g hg
  obtain ⟨r,hr,pick⟩ := from_menu W _ cs (menu_ok W free M cs ok) c hc
  by_cases eq : r = W.layout.first
  · subst r
    change c ∈ W.picks W.layout.first at pick
    rw [picks,if_pos rfl] at pick
    obtain ⟨z,_,rfl⟩ := mem_image.mp pick
    obtain ⟨p,hp⟩ := live
    have same : z = key p.val.1.val.2.2 := rows.pass p hp _ hc
    have ez := same.trans (rows.key_eq p hp)
    subst z
    exact .inl mem
  obtain ⟨reg,rt⟩ := ordinary_pick W r eq c pick g mem
  exact .inr ⟨reg,r,hr,rt⟩
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.ordinary_pick
#print axioms MarkerTerms.Menus.Book.Run.support
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
