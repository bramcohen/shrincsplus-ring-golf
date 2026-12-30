import HeavySiteHistory2752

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

def activePairs (cs : List (Code X)) := passing univ (W.accept k l N f B T t) cs

open Paid.Recovery
open Paid.Carry

def Chronology (A : Finset X) (lists : PairKey) (J : Finset ↥T) :=
  ∃ (Y : Type) (process : RecordProcess Y (Fin q) X W.allowedEdge b W.edge R A)
    (names : ↥T → Fin process.n → Fin q)
    (pos : Positions l N f lists.1 lists.2 process.n)
    (tested : (Fin process.n → Fin q) → Fin q → Bool),
    Decodes k W.layout.first.val l N f B h T J names pos ∧
    Nonempty (Covers k W.layout.first.val l N x f B h T S y t process J names near tested)

theorem schedule (own : W.Owned)
    (sink : ∀ x ∈ R, (W.layout.atSite x).role.root = none)
    (cs : List (Code X))
    (ok : cs ∈ Donor.Codes.choices W.scheme (W.allMenus free (Paid.masks k l x f y)).reverse)
    (live : (W.activePairs k l N f B T t cs).Nonempty)
    (build : ∀ A lists, collect W.scheme W.allowedEdge cs = some A → Disjoint A R →
      lists ∈ W.choices → front lists ∈ cs →
      (∀ i ∈ W.activePairs k l N f B T t cs, key i.val.1.val.2.2 = lists) →
      (W.activePairs k l N f B T t cs).Nonempty →
      W.Chronology k l N x f B h T S y t b R near A lists (W.activePairs k l N f B T t cs)) :
    Paid.Carry.Schedule k W.layout.first.val l N x f B h T S y t W.scheme W.allowedEdge b W.edge R
      (W.accept k l N f B T t) cs near := by
  obtain ⟨A,sites,dis⟩ := W.collection W.layout.first free _ own R sink cs ok
  obtain ⟨lists,mem,occ,same⟩ := W.recover free _ univ
    (fun i : ↥T => i.val.1.val.2.2) (fun i => W.seen k (unpack q (t i)).1) cs ok
  obtain ⟨Y,process,names,pos,tested,read,⟨cover⟩⟩ :=
    build A lists sites dis mem occ same live
  exact .build sites dis process names pos read tested cover
end Book

end Menus

end MarkerTerms

#print axioms MarkerTerms.Menus.Book.schedule
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
