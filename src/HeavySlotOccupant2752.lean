import HeavySlotBase2752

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
open Contacts.RootElim
variable (B : Book X)

namespace Sequence

theorem among (cs : List (Code X)) (A : Finset X)
    (eq : collect B.scheme B.allowedEdge cs = some A) (x : X) (hx : x ∈ A) :
    ∃ c ∈ cs, x ∈ B.scheme.sites c := by
  induction cs generalizing A with
  | nil =>
    simp only [collect,Option.some.injEq] at eq
    exact False.elim (notMem_empty x (eq.symm ▸ hx))
  | cons c cs ih =>
    rw [collect] at eq
    cases e : collect B.scheme B.allowedEdge cs with
    | none => simp [e] at eq
    | some V =>
      simp only [e,Option.bind] at eq
      split at eq
      · rw [← Option.some.inj eq] at hx
        rcases mem_union.mp hx with old|here
        · obtain ⟨v,hv,mem⟩ := ih V e old
          exact ⟨v,List.mem_cons_of_mem _ hv,mem⟩
        exact ⟨c,List.mem_cons_self,here⟩
      contradiction

theorem occupant {q : ℕ} (k : Fin 3) (a : Bucket q) (u : Term q)
    (cs : List (Code X)) (A : Finset X)
    (eq : collect B.scheme B.allowedEdge cs = some A)
    (pass : accepts (test u (B.seen k a)) cs)
    (x : X) (hx : x ∈ A) (out : x ∉ B.footprint (key u)) :
    ∃ i, (Event.path k (a i)).site (B.layout.atSite x).role.date = (B.layout.atSite x).point := by
  obtain ⟨c,hc,mem⟩ := among B cs A eq x hx
  have h := pass c hc
  rcases c with ⟨t,V⟩|b
  · exact h x mem
  change b = key u at h
  subst b
  exact False.elim (out mem)

theorem key_embedding {q : ℕ} (u : Term q) (xs : List Arc) (ys : List Marker)
    (eq : key u = (xs,ys)) : ∃ e : Pick xs ys ↪ Fin q, u = ⟨xs,ys,e⟩ := by
  obtain ⟨l,r,e⟩ := u
  change (l,r) = (xs,ys) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨e,rfl⟩

end Sequence

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Sequence.among
#print axioms MarkerTerms.Menus.Book.Sequence.occupant
#print axioms MarkerTerms.Menus.Book.Sequence.key_embedding
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
