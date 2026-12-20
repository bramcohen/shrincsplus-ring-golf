import Uniform2754HighSourceOrderedEventOrdMultiHelper

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem avg_head {X : Type} [Fintype X] {n : ℕ} (f : (Fin (n+1) → X) → ℚ) :
    avg f = avg (fun y => avg (fun ys => f (Fin.cons y ys))) := by
  let e := Fin.consEquiv fun _ : Fin (n+1) => X
  have h : avg f = avg (fun z => f (e z)) := by
    unfold avg
    rw [Equiv.sum_comp e,Fintype.card_congr e]
  rw [h,avgProd]
  rfl

variable (k : Fin 3) (x : Ticket) (a : ℕ)

def observed (y : Ticket) : Outcome :=
  (board k x a 4 y,decide (onS k x y (a+4)))

def allKept (xs : List Helper) (y : Fin xs.length → Ticket) :=
  ∀ i, (xs.get i).keep (y i)

theorem kept_cons (i : Helper) (xs : List Helper) (y : Ticket) (ys : Fin xs.length → Ticket) :
    allKept (i :: xs) (Fin.cons y ys) ↔ i.keep y ∧ allKept xs ys := by
  change (∀ j : Fin (xs.length+1), ((i :: xs).get j).keep ((Fin.cons y ys : Fin (xs.length+1) → Ticket) j)) ↔ _
  rw [Fin.forall_fin_succ]
  simp [allKept]

theorem list_cons {n : ℕ} (y : Ticket) (ys : Fin n → Ticket) :
    List.ofFn (fun i : Fin (n+1) => observed k x a ((Fin.cons y ys : Fin (n+1) → Ticket) i)) =
      observed k x a y :: List.ofFn (fun i => observed k x a (ys i)) := by
  rw [List.ofFn_succ]
  simp

#print axioms kept_cons
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
