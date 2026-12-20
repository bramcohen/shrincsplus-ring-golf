import Uniform2754HighSourceOrderedEventOrdSortGroup
import Uniform2754HighSourceOrderedEventOrdDrawBound

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (b : Fin 11) (xs : List Helper)
  (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (g : ℕ)

theorem book_bound (h : ∀ i ∈ xs, readyFree k x b i)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    iidValue k x (4*b.val) xs (groupPay paid fee tail g) ≤
      (xs.map (fun i => probability i.keep)).prod *
        bookPay k (4*b.val) none (statusCount xs true) (statusCount xs false) paid fee tail g
          (frequency (wordDigits b (readWord b x)) (wordDigits b)) := by
  apply (word_bound k x b xs paid fee tail g h hf hn hm).trans
  rw [group_book]

theorem book_front_bound (d : Fin 4) (h : ∀ i ∈ xs, readyFree k x b i)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    iidValue k x (4*b.val) xs (frontGroup paid fee tail g d) ≤
      (2046/2045 : ℚ)^(xs.length * d.val) * ((xs.map (fun i => probability i.keep)).prod *
        bookPay k (4*b.val) (some d) (statusCount xs true) (statusCount xs false) paid fee tail g
          (frequency (wordDigits b (readWord b x)) (wordDigits b))) := by
  apply (word_front_bound k x b xs paid fee tail g d h hf hn hm).trans
  rw [group_book]

#print axioms book_bound
#print axioms book_front_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
