import Uniform2754HighSourceOrderedEventOrdBinomialRows

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {α : Type} [Fintype α] (k : Fin 3) (a : ℕ) (p : Phase) (S : Res)

theorem rowPay_repeat (r : RankRow α) (m : ℕ) (rs : List (RankRow α)) (F : ℕ → ℚ) :
    rowPay k a p S (List.replicate m r ++ rs) F =
      countPay m (rowWeight k a p S r m)
        (fun i => rowPay k a p S rs (fun j => F (i+j))) := by
  induction m generalizing F with
  | zero => simp [countPay,rowWeight,binWeight]
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,rowPay_cons,ih,ih]
    unfold rowWeight
    rw [binPay_step]
    simp only [Nat.add_assoc]

theorem rowPay_pair (c b : RankRow α) (m n : ℕ) (F : ℕ → ℚ) :
    rowPay k a p S (List.replicate m c ++ List.replicate n b) F =
      countPay m (rowWeight k a p S c m) (fun i =>
        countPay n (rowWeight k a p S b n) (fun j => F (i+j))) := by
  rw [rowPay_repeat]
  apply congrArg (countPay m _)
  funext i
  rw [←List.append_nil (List.replicate n b),rowPay_repeat]
  have he : ∀ G, rowPay k a p S ([] : List (RankRow α)) G = G 0 := by
    intro G
    simp [rowPay,countPay,meanCounts]
  simp only [he,Nat.add_zero]

#print axioms rowPay_pair
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
