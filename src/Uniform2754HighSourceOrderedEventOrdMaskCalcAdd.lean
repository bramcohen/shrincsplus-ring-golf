import Uniform2754HighSourceOrderedEventOrdProbeLinear
import Uniform2754HighSourceOrderedEventOrdProbeProduct

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (a : ℕ) (p : Phase)

theorem fold_add (xs : List Helper) (F G : Payout) :
    refFold k a p xs (fun l => F l + G l) = refFold k a p xs F + refFold k a p xs G := by
  induction xs generalizing F G with
  | nil => rfl
  | cons i xs ih =>
    rw [refFold,refFold,refFold,←ref_add]
    congr 1
    funext o
    exact ih (fun l => F (o :: l)) (fun l => G (o :: l))

theorem fold_sum (xs : List Helper) (F : Res → Payout) (A : Finset Res) :
    refFold k a p xs (fun l => ∑ S ∈ A, F S l) = ∑ S ∈ A, refFold k a p xs (F S) := by
  induction A using Finset.induction_on with
  | empty =>
    simpa using fold_scale k a p xs (fun _ => 0) 0
  | insert i A hi ih =>
    simp only [sum_insert hi,fold_add,ih]

#print axioms fold_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
