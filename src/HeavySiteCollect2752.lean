import HeavySiteMenuPass2752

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
variable (B : Book X)

def allowedEdge (x y : X) := Eligible (B.layout.atSite x) (B.layout.atSite y)

theorem forward {x y : X} {t u : BandSites.Slot} (own : (B.layout.atSite x).role.root = some t)
    (dest : (B.layout.atSite y).role.root = some u) (h : B.allowedEdge x y) : t < u := by
  obtain ⟨v,hv,lag⟩ := h.2.2.1
  have e : v = t := Option.some.inj (hv.symm.trans own)
  subst v
  have ng : (B.layout.atSite y).role ≠ .guard := by
    intro eq
    rw [eq,Role.root] at dest
    contradiction
  rw [if_neg ng] at lag
  have hi := (Role.window dest).2
  omega

def Owned := ∀ b ∈ B.choices, ∀ x ∈ B.footprint b,
    (B.layout.atSite x).role.root = some B.layout.first

theorem collect_slots (own : B.Owned) (ts : List BandSites.Slot)
    (order : ts.Pairwise (· > ·)) (cs : List (Code X))
    (ok : cs ∈ Donor.Codes.choices B.scheme (ts.map B.menu)) :
    ∃ A, collect B.scheme B.allowedEdge cs = some A ∧
      ∀ x ∈ A, ∃ t ∈ ts, (B.layout.atSite x).role.root = some t := by
  induction ts generalizing cs with
  | nil =>
    simp only [List.map_nil,Donor.Codes.choices,mem_singleton] at ok
    subst cs
    exact ⟨∅,rfl,by simp⟩
  | cons t ts ih =>
    obtain ⟨earlier,tail⟩ := List.pairwise_cons.mp order
    rw [List.map_cons,Donor.Codes.choices] at ok
    obtain ⟨⟨c,rest⟩,hc,rfl⟩ := mem_image.mp ok
    obtain ⟨pick,list⟩ := mem_product.mp hc
    obtain ⟨A,doneA,cover⟩ := ih tail rest list
    have current := B.owns own t c pick
    have dis : Disjoint A (B.scheme.sites c) := by
      refine disjoint_left.mpr fun x hx hu => ?_
      obtain ⟨v,hv,eq⟩ := cover x hx
      exact (ne_of_lt (earlier v hv)) (Option.some.inj (eq.symm.trans (current x hu)))
    have out : outward B.allowedEdge (B.scheme.sites c) (A ∪ B.scheme.sites c) := by
      intro x hx y hy edge
      rcases mem_union.mp hy with old|here
      · obtain ⟨v,hv,eq⟩ := cover y old
        exact lt_asymm (earlier v hv) (B.forward (current x hx) eq edge)
      exact lt_irrefl t (B.forward (current x hx) (current y here) edge)
    refine ⟨A ∪ B.scheme.sites c,?_,?_⟩
    · change collect B.scheme B.allowedEdge (c :: rest) = _
      rw [collect,doneA]
      simp [dis,out]
    intro x hx
    rcases mem_union.mp hx with old|here
    · obtain ⟨v,hv,eq⟩ := cover x old
      exact ⟨v,List.mem_cons_of_mem _ hv,eq⟩
    exact ⟨t,List.mem_cons_self,current x here⟩

theorem no_sink (own : B.Owned) (ts : List BandSites.Slot)
    (order : ts.Pairwise (· > ·)) (cs : List (Code X))
    (ok : cs ∈ Donor.Codes.choices B.scheme (ts.map B.menu)) (R : Finset X)
    (sink : ∀ x ∈ R, (B.layout.atSite x).role.root = none) :
    ∃ A, collect B.scheme B.allowedEdge cs = some A ∧ Disjoint A R := by
  obtain ⟨A,eq,m⟩ := B.collect_slots own ts order cs ok
  refine ⟨A,eq,disjoint_left.mpr fun x hx hr => ?_⟩
  obtain ⟨t,_,ht⟩ := m x hx
  rw [sink x hr] at ht
  contradiction
end Book
end Menus

end MarkerTerms

#print axioms MarkerTerms.Menus.Book.forward
#print axioms MarkerTerms.Menus.Book.collect_slots
#print axioms MarkerTerms.Menus.Book.no_sink
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
