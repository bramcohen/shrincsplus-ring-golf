import Uniform2754HighSourceOrderedEventOrdTargetAverage
import Uniform2754HighSourceOrderedEventOrdSortOverflow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (b : Fin 11) (K : Ticket → Prop) (xs : List Helper) (q : ℕ)
  (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (g : ℕ)

theorem target_overflow_bound (hq : xs.length ≤ q) (hK : freeWord b K)
    (h : ∀ x, K x → ∀ i ∈ xs, readyFree k x b i)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    weight K (fun x => iidValue k x (4*b.val) xs (groupPay paid fee tail g)) ≤
      probability K * ((xs.map (fun i => probability i.keep)).prod *
        targetMix (targetKey b) (bookPay k (4*b.val) none
          q 0 paid fee tail g)) := by
  apply target_le b K hK
  intro x hx
  exact book_overflow k x b xs q paid fee tail g hq (h x hx) hf hn hm

theorem target_overflow_front_bound (d : Fin 4) (hq : xs.length ≤ q) (hK : freeWord b K)
    (h : ∀ x, K x → ∀ i ∈ xs, readyFree k x b i)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    weight K (fun x => iidValue k x (4*b.val) xs (frontGroup paid fee tail g d)) ≤
      probability K * ((xs.map (fun i => probability i.keep)).prod *
        targetMix (targetKey b) (bookPay k (4*b.val) none
          q 0 paid fee tail g)) := by
  apply target_le b K hK
  intro x hx
  exact book_overflow_front k x b xs q paid fee tail g d hq (h x hx) hf hn hm

#print axioms target_overflow_bound
#print axioms target_overflow_front_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
