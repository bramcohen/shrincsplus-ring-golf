import HeavyOwnerGroups2752
import Uniform2752LargeFirstNear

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

variable {X : Type}

def cons (p : Σ _ : X, List X) := p.1 :: p.2

theorem inj : Function.Injective (cons (X:=X)) := by
  rintro ⟨x,xs⟩ ⟨y,ys⟩ h
  obtain ⟨rfl,rfl⟩ := List.cons.inj h
  rfl

def lists : ℕ → Finset X → Finset (List X)
  | 0, _ => {[]}
  | n+1, s => (s.sigma fun x => lists n (s.erase x)).image cons

theorem spec (n : ℕ) (s : Finset X) (xs : List X) :
    xs ∈ lists n s ↔ xs.length = n ∧ xs.Nodup ∧ ∀ x ∈ xs, x ∈ s := by
  induction n generalizing s xs with
  | zero => simp [lists]
  | succ n ih =>
    rw [lists,mem_image]
    constructor
    · rintro ⟨⟨x,ys⟩,h,rfl⟩
      obtain ⟨hx,hy⟩ := mem_sigma.mp h
      obtain ⟨len,nd,all⟩ := (ih _ _).mp hy
      refine ⟨congrArg Nat.succ len,List.nodup_cons.mpr
        ⟨fun m => notMem_erase _ _ (all x m),nd⟩,?_⟩
      intro y m
      rcases List.mem_cons.mp m with rfl|m
      · exact hx
      exact mem_of_mem_erase (all y m)
    · rintro ⟨len,nd,all⟩
      cases xs with
      | nil => simp at len
      | cons x ys =>
        refine ⟨⟨x,ys⟩,mem_sigma.mpr ⟨all x List.mem_cons_self,(ih _ _).mpr ?_⟩,rfl⟩
        obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
        refine ⟨Nat.succ.inj len,tail,fun y hy => mem_erase.mpr ⟨?_,all y (List.mem_cons_of_mem x hy)⟩⟩
        rintro rfl
        exact out hy

end MarkerTerms

#print axioms MarkerTerms.inj
#print axioms MarkerTerms.spec
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
