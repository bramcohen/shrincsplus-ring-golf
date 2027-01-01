import HeavyRecordGuard2752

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

namespace Paid
open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (k : Fin 3) (j : ℕ)

namespace Recovery

variable (l : Timeline) (N : Fin 5) (x : Core k)

def Known (u : Index k l N q) :=
  u.2.1 ∈ GuardPower.Exchange.canonical (endCount l) N.val ∧
    leftNames u.2.1 = homes k x u.1

theorem of_live (s : Source q) (D : Finset (List Arc)) (n c : List Arc → ℕ)
    (d : Fin N.val → ↥shifts) (S : Finset (Fin q)) (u : Index k l N q)
    (hu : u ∈ liveSet s k j l D n c N d x S) : Known k l N x u := by
  obtain ⟨hi,pos⟩ := mem_filter.mp hu
  refine ⟨(mem_product.mp (mem_product.mp hi).2).1,?_⟩
  obtain ⟨p,t,ht,_⟩ := exists_trial s k j l c N d x S u pos
  obtain ⟨hc,_,_,_,home,_⟩ := (mem_filter.mp ht).2
  exact home.trans (center_eq k x u.1 t hc)

variable (u w : Index k l N q)

theorem index_eq (hu : Known k l N x u) (hw : Known k l N x w)
    (tapes : u.1 = w.1) (marks : u.2.2 = w.2.2)
    (extra : ∀ i, u.2.1 (.inr i) = w.2.1 (.inr i)) : u = w := by
  have home : leftNames u.2.1 = leftNames w.2.1 := by rw [hu.2,hw.2,tapes]
  exact Prod.ext tapes (Prod.ext (key_eq _ _ hu.1 hw.1 home extra) marks)

def encodes (xs : List Arc) (ys : List Marker) (names : Pick xs ys → Fin q) (z : Term q) :=
  ∃ e : Pick xs ys ↪ Fin q, z = ⟨xs,ys,e⟩ ∧ ∀ i, e i = names i

theorem unique_term {xs : List Arc} {ys : List Marker} {names : Pick xs ys → Fin q}
    {z y : Term q} (hz : encodes xs ys names z) (hy : encodes xs ys names y) : z = y := by
  obtain ⟨e,rfl,he⟩ := hz
  obtain ⟨g,rfl,hg⟩ := hy
  have eq : e = g := Function.Embedding.ext fun i => (he i).trans (hg i).symm
  rw [eq]
end Recovery

end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.Recovery.of_live
#print axioms MarkerTerms.Paid.Recovery.index_eq
#print axioms MarkerTerms.Paid.Recovery.unique_term
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
