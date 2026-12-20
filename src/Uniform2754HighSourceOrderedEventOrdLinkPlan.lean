import Uniform2754HighSourceOrderedEventOrdSliceBound
import Uniform2754HighSourceOrderedEventOrdSliceOverflow
import Uniform2754HighSourceOrderedEventOrdSliceIntegrate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- The fee and paid status at each day, additional companions at exit,
and a continuation indexed by the capped end count. -/
structure Plan where
  phase : Phase
  paid : Res
  fee : Fin 4 → ℚ
  extra : ℕ
  tail : ℕ → ℚ
  capacity : ℕ

def Plan.pay (P : Plan) : Payout :=
  match P.phase with
  | none => groupPay P.paid P.fee P.tail P.extra
  | some d => frontGroup P.paid P.fee P.tail P.extra d

def Plan.factor (P : Plan) (n : ℕ) : ℚ :=
  match P.phase with
  | none => 1
  | some d => (2046/2045 : ℚ)^(n*d.val)

def Plan.price (P : Plan) (k : Fin 3) (b : Fin 11) (n c : ℕ) : ℚ :=
  if 16 ≤ c then
    targetMix (targetKey b) (bookPay k (4*b.val) none P.capacity 0 P.paid P.fee P.tail P.extra)
  else
    P.factor n * targetMix (targetKey b)
      (bookPay k (4*b.val) P.phase c (n-c) P.paid P.fee P.tail P.extra)

structure Plan.Valid (P : Plan) (n : ℕ) : Prop where
  size : n ≤ P.capacity
  fees : ∀ i, 0 ≤ P.fee i ∧ P.fee i ≤ 1
  nn : ∀ i ≤ 16, 0 ≤ P.tail i
  mono : ∀ i < 16, P.tail i ≤ P.tail (i+1)

theorem status_total (xs : List Helper) :
    statusCount xs false = xs.length - statusCount xs true := by
  have h := (sort_status (xs.map Helper.companion)).length_eq
  simp only [List.length_map,List.length_append,List.length_replicate] at h
  unfold statusCount
  omega

#print axioms status_total
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
