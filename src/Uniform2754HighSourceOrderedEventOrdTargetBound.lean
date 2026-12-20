import Uniform2754HighSourceOrderedEventOrdTargetAverage

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (b : Fin 11) (K : Ticket → Prop) (xs : List Helper)
  (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (g : ℕ)

theorem target_bound (hK : freeWord b K)
    (h : ∀ x, K x → ∀ i ∈ xs, readyFree k x b i)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    weight K (fun x => iidValue k x (4*b.val) xs (groupPay paid fee tail g)) ≤
      probability K * ((xs.map (fun i => probability i.keep)).prod *
        targetMix (targetKey b) (bookPay k (4*b.val) none
          (statusCount xs true) (statusCount xs false) paid fee tail g)) := by
  apply target_le b K hK
  intro x hx
  exact book_bound k x b xs paid fee tail g (h x hx) hf hn hm

theorem target_front_bound (d : Fin 4) (hK : freeWord b K)
    (h : ∀ x, K x → ∀ i ∈ xs, readyFree k x b i)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) :
    weight K (fun x => iidValue k x (4*b.val) xs (frontGroup paid fee tail g d)) ≤
      probability K * ((2046/2045 : ℚ)^(xs.length*d.val) * (xs.map (fun i => probability i.keep)).prod *
        targetMix (targetKey b) (bookPay k (4*b.val) (some d)
          (statusCount xs true) (statusCount xs false) paid fee tail g)) := by
  apply target_le b K hK
  intro x hx
  rw [mul_assoc]
  exact book_front_bound k x b xs paid fee tail g d (h x hx) hf hn hm

#print axioms target_bound
#print axioms target_front_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
