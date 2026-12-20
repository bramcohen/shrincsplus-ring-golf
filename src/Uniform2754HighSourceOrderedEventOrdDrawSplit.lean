import Uniform2754HighSourceOrderedEventOrdDrawMix
import Uniform2754HighSourceOrderedEventOrdMultiIndependent

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (b : Fin 11)

/-- Partition every helper independently by the word in this block.
This equality uses no assumption on the rank dependence of the log. -/
theorem split_actual (xs : List Helper) (F : Payout) :
    mix (xs.map (wordRow b x)) (fun ys => actualFold k x (4*b.val) ys F) =
      actualFold k x (4*b.val) xs F := by
  induction xs generalizing F with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons,mix,actualFold]
    simp only [actualFold,realValue,wordRow,one_mul]
    simp_rw [mix_weight,ih]
    exact word_partition b x i _

theorem split_iid (xs : List Helper) (F : Payout) :
    iidValue k x (4*b.val) xs F =
      mix (xs.map (wordRow b x)) (fun ys => iidValue k x (4*b.val) ys F) := by
  simp only [iid_eq,split_actual]

#print axioms split_iid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
