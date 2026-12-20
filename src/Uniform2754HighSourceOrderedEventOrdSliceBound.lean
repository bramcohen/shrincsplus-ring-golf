import Uniform2754HighSourceOrderedEventOrdTargetBound
import Uniform2754HighSourceOrderedEventOrdSliceReady

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (b : Fin 11) (x : Ticket) (xs : List Helper)
  (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (g : ℕ)

theorem past_bound
    (h : ∀ i ∈ xs, readyFree k x b i)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    weight (targetPast k b x) (fun x => iidValue k x (4*b.val) xs (groupPay paid fee tail g)) ≤
      probability (targetPast k b x) * ((xs.map (fun i => probability i.keep)).prod *
        targetMix (targetKey b) (bookPay k (4*b.val) none
          (statusCount xs true) (statusCount xs false) paid fee tail g)) :=
  target_bound k b _ xs paid fee tail g (past_stable k b x)
    (past_all k b x xs h) hf hn hm

theorem past_front_bound (d : Fin 4)
    (h : ∀ i ∈ xs, readyFree k x b i)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    weight (targetPast k b x) (fun x => iidValue k x (4*b.val) xs (frontGroup paid fee tail g d)) ≤
      probability (targetPast k b x) * ((2046/2045 : ℚ)^(xs.length*d.val) * (xs.map (fun i => probability i.keep)).prod *
        targetMix (targetKey b) (bookPay k (4*b.val) (some d)
          (statusCount xs true) (statusCount xs false) paid fee tail g)) :=
  target_front_bound k b _ xs paid fee tail g d (past_stable k b x)
    (past_all k b x xs h) hf hn hm

#print axioms past_bound
#print axioms past_front_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
