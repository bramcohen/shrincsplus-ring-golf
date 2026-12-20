import Uniform2754HighSourceOrderedEventOrdTargetOverflow
import Uniform2754HighSourceOrderedEventOrdSliceReady

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (b : Fin 11) (x : Ticket) (xs : List Helper) (q : ℕ)
  (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (g : ℕ)

theorem past_overflow_bound (hq : xs.length ≤ q)
    (h : ∀ i ∈ xs, readyFree k x b i)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    weight (targetPast k b x) (fun x => iidValue k x (4*b.val) xs (groupPay paid fee tail g)) ≤
      probability (targetPast k b x) * ((xs.map (fun i => probability i.keep)).prod *
        targetMix (targetKey b) (bookPay k (4*b.val) none
          q 0 paid fee tail g)) :=
  target_overflow_bound k b _ xs q paid fee tail g hq (past_stable k b x)
    (past_all k b x xs h) hf hn hm

theorem past_overflow_front_bound (d : Fin 4) (hq : xs.length ≤ q)
    (h : ∀ i ∈ xs, readyFree k x b i)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    weight (targetPast k b x) (fun x => iidValue k x (4*b.val) xs (frontGroup paid fee tail g d)) ≤
      probability (targetPast k b x) * ((xs.map (fun i => probability i.keep)).prod *
        targetMix (targetKey b) (bookPay k (4*b.val) none
          q 0 paid fee tail g)) :=
  target_overflow_front_bound k b _ xs q paid fee tail g d hq (past_stable k b x)
    (past_all k b x xs h) hf hn hm

#print axioms past_overflow_bound
#print axioms past_overflow_front_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
