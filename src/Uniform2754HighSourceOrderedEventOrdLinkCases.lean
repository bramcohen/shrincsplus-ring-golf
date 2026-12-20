import Uniform2754HighSourceOrderedEventOrdLinkPlan

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (b : Fin 11) (x : Ticket) (xs : List Helper) (P : Plan)

theorem one_block (h : ∀ i ∈ xs, readyFree k x b i) (hp : P.Valid xs.length) :
    weight (targetPast k b x) (fun w => iidValue k w (4*b.val) xs P.pay) ≤
      probability (targetPast k b x) * ((xs.map (fun i => probability i.keep)).prod *
        P.price k b xs.length (statusCount xs true)) := by
  rw [Plan.price,Plan.pay]
  by_cases hc : 16 ≤ statusCount xs true
  · rw [if_pos hc]
    cases he : P.phase with
    | none =>
      exact past_overflow_bound k b x xs P.capacity _ _ _ _ hp.size h hp.fees hp.nn hp.mono
    | some d =>
      exact past_overflow_front_bound k b x xs P.capacity _ _ _ _ d hp.size h hp.fees hp.nn hp.mono
  · rw [if_neg hc]
    rw [←status_total,Plan.factor]
    cases he : P.phase with
    | none =>
      simpa only [one_mul] using
        past_bound k b x xs P.paid P.fee P.tail P.extra h hp.fees hp.nn hp.mono
    | some d =>
      have hu := past_front_bound k b x xs P.paid P.fee P.tail P.extra d h hp.fees hp.nn hp.mono
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hu

#print axioms one_block
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
