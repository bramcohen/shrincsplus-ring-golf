import Uniform2754HighSourceOrderedEventOrdMultiAverage
import Uniform2754HighSourceOrderedEventOrdMultiFold

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (a : ℕ)

def iidValue (xs : List Helper) (F : Payout) :=
  weight (allKept xs) (fun y => F (List.ofFn (fun i => observed k x a (y i))))

theorem iid_cons (j : Helper) (xs : List Helper) (F : Payout) :
    iidValue k x a (j :: xs) F =
      realValue k x a j (fun o => iidValue k x a xs (fun l => F (o :: l))) := by
  unfold iidValue realValue weight
  rw [avg_head (n := xs.length)]
  congr 1
  funext y
  by_cases h : j.keep y
  · simp only [kept_cons,h,true_and,ite_true]
    congr 1
    funext ys
    exact congrArg (fun l => if allKept xs ys then F l else 0) (list_cons k x a y ys)
  simp only [kept_cons,h,false_and,ite_false,avgConst]

theorem iid_eq (xs : List Helper) (F : Payout) :
    iidValue k x a xs F = actualFold k x a xs F := by
  induction xs generalizing F with
  | nil =>
    have e : ∀ y, allKept [] y := by
      intro y i
      exact Fin.elim0 i
    simp [iidValue,weight,e,avgConst,actualFold]
  | cons j xs ih =>
    rw [iid_cons,actualFold]
    simp only [ih]

#print axioms iid_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
